import { test } from "node:test";
import assert from "node:assert/strict";
import { stirap } from "../../../js/stirap.js";
import { Courier, MISSIONS, evaluate } from "../../../demos/stirap-courier.js";
import { find } from "../../../demos/all.js";
import { Run } from "../../../demos/kit/run.js";

const close = (a, b, tol) => assert.ok(Math.abs(a-b) <= tol, String(a)+" vs "+String(b)+" (tol "+tol+")");

test("dark eigenvector is normalized and has zero relay coupling on resonance", () => {
  assert.equal(stirap.darkState({pump:0, stokes:0}),null);
  for (const [pump,stokes] of [[0,2],[2,0],[1,2],[-3,4],[1e308,1e308]]) {
    const v=stirap.darkState({pump,stokes});
    close(v.reduce((s,x)=>s+x*x,0),1,1e-14);
    close(v[1],0,0);
    // Scale before dot product to prevent overflow in edge input.
    const n=Math.max(Math.abs(pump),Math.abs(stokes));
    close((pump/n)*v[0]+(stokes/n)*v[2],0,1e-14);
  }
});

test("zero drive leaves the initial state unchanged; invalid ranges are rejected", () => {
  const r=stirap.evolve({amplitude:0,detuning:3,twoPhoton:1});
  assert.equal(r.fidelity,0);assert.equal(r.maximumIntermediate,0);assert.equal(r.normError,0);
  assert.throws(()=>stirap.evolve({duration:0}),RangeError);
  assert.throws(()=>stirap.evolve({width:NaN}),RangeError);
  assert.throws(()=>stirap.evolve({steps:1}),RangeError);
});

// Independent SciPy DOP853 adaptive complex ODE reference (script in tests/reference/stirap.py).
// The middle peak is sampled on 100001 uniform intervals by dense interpolation, not taken from the JS integrator.
const cases = [
  [[90,1,.2,.12,0,0], [0.99999793853064,0.026401582467036]],
  [[90,1,-.2,.12,0,0], [0.38673227093104,0.99949107404548]],
  [[45,2.6,.15,.13,0,0], [0.99996394666893,0.016018394996921]],
  [[65,1.8,.2,.12,.8,.035], [0.99696832271603,0.02397684843217]],
  [[31,1.25,.155,.12,0,0], [0.99627052719293,0.069734507380264]],
];
function input([duration, amplitude, delay, width, detuning, twoPhoton]) {
  return {duration, amplitude, delay, width, detuning, twoPhoton};
}
test("full complex evolution matches independent adaptive reference, including detuning and reverse pulse order", () => {
  for (const [p,[f,peak]] of cases) {
    const r=stirap.evolve({...input(p),steps:10000});
    close(r.fidelity,f,2e-8);close(r.maximumIntermediate,peak,1e-6);
    assert.ok(r.normError < 1e-8);
    assert.equal(r.points.length,241);
    assert.equal(r.points.at(-1).t,p[0]);
  }
});
test("halving RK4 step improves reversed-order final fidelity against external reference", () => {
  const [p,[f]]=cases[1], errors=[300,600,1200].map(steps=>Math.abs(stirap.evolve({...input(p),steps}).fidelity-f));
  assert.ok(errors[1]<errors[0]/8, errors); assert.ok(errors[2]<errors[1]/8, errors);
});
test("three missions can be beaten without cheating their constraints, and preserve score across settings", () => {
  const good=[
    {duration:60,amplitude:1.25,delay:.19,width:.14},
    {duration:50,amplitude:1.75,delay:.19,width:.14},
    {duration:70,amplitude:1.6,delay:.19,width:.14},
  ];
  const run=new Courier({...good[0],mission:0});
  for(let mission=0;mission<MISSIONS.length;mission++){
    run.set({...good[mission],mission});run.launch();run.advance(good[mission].duration);
    const frame=run.frame();
    assert.ok(frame.finished && frame.scored && frame.outcome.won);
    assert.equal(Object.keys(frame.records).length,mission+1);
    assert.equal(frame.attempts,1);
  }
  run.resetContract();
  assert.equal(Object.keys(run.frame().records).length,3);
});
test("a reversed pulse trial fails and seeking cannot grant credit", () => {
  const p={mission:0,duration:90,amplitude:1,delay:-.2,width:.12};
  const run=new Courier(p);run.launch();run.advance(90);
  assert.equal(run.frame().outcome.won,false);assert.deepEqual(run.frame().records,{});
  run.set({...p,delay:.2});run.seek(90);
  assert.equal(run.frame().scored,false);assert.deepEqual(run.frame().records,{});
  assert.equal(evaluate({...p,duration:101},{fidelity:1,maximumIntermediate:0}).won,false);
  assert.equal(evaluate({...p,amplitude:1.51},{fidelity:1,maximumIntermediate:0}).won,false);
});
test("the curves have enough points for every turn between the states, and give the result that the solver gives by itself", () => {
  const p={mission:0,duration:125,amplitude:3,delay:-.1,width:.14}, f=new Courier(p).frame();
  let turns=0;
  for(let i=1;i<f.points.length-1;i++) if(f.points[i][2]>f.points[i-1][2]&&f.points[i][2]>=f.points[i+1][2]&&f.points[i][2]>.3) turns++;
  assert.ok(turns>25&&f.points.length>12*turns,`${turns} turns on ${f.points.length} points`);
  close(f.fidelity,stirap.evolve({...p,detuning:0,twoPhoton:0}).fidelity,1e-12);
});
test("registered demo integrates through normal Run API and replays deterministically",()=>{
  const d=find("stirap-courier");assert.equal(d.kind,"games");
  const p={mission:0,duration:60,amplitude:1.25,delay:.19,width:.14};
  const a=new Run(d,p,{seed:1}),b=new Run(d,p,{seed:2});
  a.act("launch"); b.act("launch"); a.advance(60);
  for(let i=0;i<60;i++)b.advance(1);
  assert.deepEqual(a.frame,b.frame); assert.ok(a.readings.won);
});


test("page controls dispatch, show a win, unlock the next contract and preserve the score", async () => {
  // The same deterministic DOM+Canvas stand-in used by the existing gallery tests.
  const { parse, settle, run } = await import("../page.mjs");
  const { page } = await import("../../../tools/pages.mjs");
  const { place } = await import("../../../demos/page.js");
  const demo = find("stirap-courier");
  parse(page(demo));
  const view = place(demo, document.querySelector(".demo"));
  try {
    settle([document.querySelector(".demo")]); await run(3);
    for (const [k,v] of Object.entries({ duration:60, amplitude:1.25, delay:.19, width:.14 })) {
      const e = document.querySelector('[data-param="' + k + '"]');
      e.value=String(v); e.fire("input"); e.fire("change");
    }
    await run(3);
    const button = text => document.querySelectorAll("button").find(e => e.textContent === text);
    button("Dispatch courier").click();
    await run(130, () => document.querySelector(".figure b").textContent === "Delivered");
    assert.equal(document.querySelector(".figure b").textContent,"Delivered");
    assert.equal(button("Next contract").disabled,false);
    assert.equal(view.readings.won,1);
    button("Next contract").click(); await run(2);
    assert.equal(view.params.mission,1);
    assert.equal(Object.keys(view.shown.frame.records).length,1);
  } finally { view.destroy(); }
});

test("a relay that loses: what is left and what is lost add up, and Stokes first loses least", () => {
  for (const loss of [0, 0.3, 5]) {
    const {fidelity, points, lost, normError} = stirap.evolve({duration: 75, delay: .19, loss});
    const {initial, intermediate} = points.at(-1);
    close(initial + intermediate + fidelity + lost, 1, 1e-5);
    assert.ok(normError < 1e-5);
  }
  // With the relay cut off from the destination, and driven weakly, it empties the origin at the rate P²/Γ.
  const weak = stirap.evolve({duration: 400, amplitude: .05, width: .5, delay: 0, loss: 4, twoPhoton: 50});
  const area = Array.from({length: 4000}, (_, i) => (.05 * Math.exp(-.5 * (((i + .5) / 4000 - .5) / .5) ** 2)) ** 2 * .1).reduce((a, b) => a + b);
  close(weak.points.at(-1).initial, Math.exp(-area / 4), 1e-3);
  const [first, last] = [.19, -.19].map((delay) => stirap.evolve({duration: 75, amplitude: 2, delay, loss: 1}).lost);
  assert.ok(first < .1 && last > .9, `${first}, ${last}`);
  assert.throws(() => stirap.evolve({loss: -1}), RangeError);
  const run = new Courier({mission: 0, duration: 60, amplitude: 1.25, delay: .19, width: .14, loss: .1});
  run.launch();
  run.advance(60);
  assert.deepEqual(run.frame().records, {}, "with a loss of one's own no contract is cleared");
});
