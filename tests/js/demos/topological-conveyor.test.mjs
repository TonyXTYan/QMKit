import {test} from "node:test";
import assert from "node:assert/strict";
import {Pump,simulate,berryIndex,idealIndex,minimumGap} from "../../../js/rice-mele.js";
import {Conveyor,MISSIONS,USUAL,counts,cyclesOf,evaluate} from "../../../demos/topological-conveyor.js";
import {find} from "../../../demos/all.js";
import {film,run} from "../../../demos/index.js";
import {asPage} from "../../../demos/kit/advanced.js";
import {read} from "../../../demos/kit/given.js";
import {settle} from "../../../demos/kit/define.js";
const near=(a,b,tol)=>assert.ok(Math.abs(a-b)<tol,`${a} vs ${b}; tolerance ${tol}`);
test("band index is quantized, reversed by orientation, and vanishes for a displaced loop",()=>{
  near(berryIndex(),1,1e-10);
  near(berryIndex({direction:-1}),-1,1e-10);
  near(berryIndex({bias:1.6}),0,1e-10);
  assert.equal(berryIndex({bias:1.15}),null);
  assert.equal(idealIndex({bias:1.15}),null);
  near(minimumGap({bias:1.15}),0,1e-10);
});
test("real-time transport is near one for a slow gapped cycle and nonquantized for rapid driving",()=>{
  const slow=simulate(),fast=simulate({duration:2}),rev=simulate({direction:-1}),trivial=simulate({bias:1.6,duration:120});
  near(slow.q,1,.003);assert.ok(slow.excitation<.002);near(rev.q,-slow.q,1e-10);near(trivial.q,0,.03);
  assert.ok(fast.excitation>.2&&Math.abs(fast.q-1)>.2);assert.ok(slow.normError<1e-11&&fast.normError<1e-11);
});
test("midpoint evolution converges with time step",()=>{
  const ref=simulate({duration:8,nk:48,dt:.00625}).q;
  const e=[.1,.05,.025].map(dt=>Math.abs(simulate({duration:8,nk:48,dt}).q-ref));
  assert.ok(e[1]<e[0]/3&&e[2]<e[1]/3,`errors ${e}`);
});
// Independent reference integrates complex Schrödinger amplitudes instead of Bloch rotations.
// Explicit 4th order Runge–Kutta + trapezoidal quadrature for current; no production helpers used.
function rk4Reference({J=1,delta=.4,Delta=.8,bias=.17,duration=3,nk=16,steps=6000}={}){
  const h=duration/steps;
  const d=(k,t)=>[J+delta*Math.cos(2*Math.PI*t/duration)+(J-delta*Math.cos(2*Math.PI*t/duration))*Math.cos(k),(J-delta*Math.cos(2*Math.PI*t/duration))*Math.sin(k),Delta*Math.sin(2*Math.PI*t/duration)+bias];
  const f=(k,t,[ar,ai,br,bi])=>{const [x,y,z]=d(k,t);return [z*ai+x*bi-y*br,-z*ar-x*br-y*bi,x*ai+y*ar-z*bi,-x*ar+y*ai+z*br];};
  const add=(a,b,c)=>a.map((x,j)=>x+b[j]*c);
  const obs=(k,t,[ar,ai,br,bi])=>{const sx=2*(ar*br+ai*bi),sy=2*(ar*bi-ai*br),sz=ar*ar+ai*ai-br*br-bi*bi;const [x,y,z]=d(k,t),w=J-delta*Math.cos(2*Math.PI*t/duration);return {v:w*(-Math.sin(k)*sx+Math.cos(k)*sy),ex:(1+(x*sx+y*sy+z*sz)/Math.hypot(x,y,z))/2};};
  let q=0,ex=0;
  for(let j=0;j<nk;j++){
    const k=-Math.PI+2*Math.PI*j/nk,[x,y,z]=d(k,0),m=Math.hypot(x,y,z),b=Math.sqrt((1+z/m)/2);
    let a=[-x/(2*m*b),y/(2*m*b),b,0],v=obs(k,0,a).v,qi=0;
    for(let i=0;i<steps;i++){
      const t=i*h,k1=f(k,t,a),k2=f(k,t+h/2,add(a,k1,h/2)),k3=f(k,t+h/2,add(a,k2,h/2)),k4=f(k,t+h,add(a,k3,h));
      a=a.map((x,l)=>x+h*(k1[l]+2*k2[l]+2*k3[l]+k4[l])/6);
      const next=obs(k,t+h,a).v;qi+=(v+next)*h/2;v=next;
    }
    q+=qi/nk;ex+=obs(k,duration,a).ex/nk;
  }
  return {q,ex};
}
test("independent complex-amplitude RK4 reference agrees with Bloch/current solver",()=>{
  const opts={delta:.4,Delta:.8,bias:.17,duration:3,nk:16};
  const ref=rk4Reference(opts),actual=simulate({...opts,dt:.002});
  near(actual.q,ref.q,2e-6);near(actual.excitation,ref.ex,2e-6);
});
test("input and time guards, deterministic fixed steps",()=>{
  assert.throws(()=>new Pump({nk:0}),RangeError);assert.throws(()=>new Pump({duration:Infinity}),RangeError);
  const p=new Pump();assert.throws(()=>p.step(-1),RangeError);assert.throws(()=>p.advance(NaN),RangeError);
  p.advance(10);assert.ok(p.frame().normError<1e-11);p.advance(1e6);near(p.t,p.end,1e-10);
});

// --- the game ---------------------------------------------------------------------------------------------------------------------
const demo=find("topological-conveyor");
const GOOD=[
  {mission:0,contrast:.55,stagger:1,duration:16},
  {mission:1,contrast:.45,stagger:.7,duration:12,direction:"reverse"},
  {mission:2,contrast:.45,stagger:.8,duration:20},
];
/** The same run in the module's own words. */
const asPump=(p)=>({delta:p.contrast,Delta:p.stagger,bias:p.bias,duration:p.duration,direction:p.direction==="reverse"?-1:1,cycles:cyclesOf(p),nk:p.momenta,dt:p.dt});
test("each assignment fails as it is given, can be delivered, and keeps its score while others are played",()=>{
  const game=new Conveyor(settle(demo));
  const deliver=(p)=>{game.set(p);game.launch();game.advance(game.end);return game.frame();};
  MISSIONS.forEach((m,mission)=>{
    const bad=deliver(settle(demo,{mission}));
    assert.ok(bad.finished&&!bad.result.won&&!(mission in bad.records));
    const p=settle(demo,GOOD[mission]),good=deliver(p),direct=simulate(asPump(p));
    assert.ok(good.result.won&&good.records[mission]===good.result.score&&good.result.score>=100);
    near(good.q,direct.q,1e-12);near(good.excitation,direct.excitation,1e-12);
    assert.deepEqual([Object.keys(good.records).length,good.attempts],[mission+1,2]);
  });
  const quick=settle(demo,{...GOOD[0],duration:15}),end=simulate(asPump(quick));
  assert.ok(evaluate(quick,end).won&&evaluate(quick,end).score>evaluate(settle(demo,GOOD[0]),simulate(asPump(settle(demo,GOOD[0])))).score,"time to spare is worth more");
  assert.equal(evaluate({...quick,duration:19},end).won,false);
});
test("a delivery is judged by the state at its very end, also where that lies between two steps",()=>{
  // 0.024997 is in the upper band at the last whole step, and 0.025008 at the end, where 0.025 is allowed.
  const p=settle(demo,{contrast:.55,stagger:.53936,duration:16.013}),game=new Conveyor(p);
  game.launch();game.advance(20);
  const {result,excitation,records}=game.frame();
  assert.ok(excitation>.025&&!result.won&&!result.checks.loss);
  assert.deepEqual([result,records],[evaluate(p,game.frame()),{}]);
  near(excitation,simulate(asPump(p)).excitation,1e-10);
});
test("a trial, a look back and an experiment earn nothing",()=>{
  const p=settle(demo,GOOD[0]),game=new Conveyor(p);
  game.advance(20);
  assert.deepEqual([game.frame().finished,game.frame().result,game.frame().records],[true,null,{}]);
  game.launch();game.advance(3);game.seek(16);
  assert.deepEqual(game.frame().records,{});
  for(const more of [{limits:"off"},{momenta:40},{dt:.05}]){
    const other=settle(demo,{...GOOD[0],...more});
    assert.ok(!counts(other));
    game.set(other);game.launch();game.advance(20);
    assert.deepEqual([game.frame().result,game.frame().records],[null,{}]);
  }
  assert.ok(counts(p)&&counts({...p,momenta:320,dt:.0125}));
  assert.deepEqual(USUAL,{momenta:p.momenta,dt:p.dt});
});
test("any moment can be gone back to, and is the same however it was reached",()=>{
  const p={...GOOD[2],limits:"off",cycles:2,bias:.35};
  const it=run(demo,p),other=run(demo,p);
  for(const t of [7.013,31.4,40,12.337,3.2,3.21,0,25]){
    it.seek(t);
    const pump=new Pump(asPump(it.params));
    for(let i=1;i<=Math.floor(t/.025+1e-9);i++){pump.step(.025);pump.t=i*.025;}
    if(t-pump.t>1e-12)pump.step(t-pump.t);
    const f=pump.frame();
    for(const [a,b] of [[it.readings.carried,f.q],[it.readings.excitation,f.excitation],[it.readings.onA,f.subA],[it.readings.current,f.current],[it.readings.theta,f.theta]])near(a,b,1e-10);
    other.reset();other.advance(t);
    assert.deepEqual(it.frame.curve.map(([a])=>a),other.frame.curve.map(([a])=>a));
    assert.ok(it.frame.curve.length<=402&&it.frame.curve.every(([a])=>a<=t+1e-12));
  }
});
test("an assignment narrows the settings and brings those to start from, and without its limits all of the range is there",()=>{
  MISSIONS.forEach((m,mission)=>{
    const p=settle(demo,{mission});
    for(const [k,v] of Object.entries(m.initial))assert.equal(p[k],v,k);
    const most=settle(demo,{mission,contrast:1,stagger:3,bias:3,duration:60});
    assert.deepEqual([most.contrast,most.stagger,most.bias,most.duration*cyclesOf(most)],[m.contrast,m.stagger,m.bias[1],m.deadline]);
    const least=settle(demo,{mission,contrast:0,stagger:0,bias:-3,duration:0});
    assert.deepEqual([least.contrast,least.stagger,least.bias,least.duration],[.1,.2,m.bias[0],2]);
  });
  const wide=settle(demo,{limits:"off",contrast:1,stagger:3,bias:-3,duration:60,cycles:6});
  assert.deepEqual([wide.contrast,wide.stagger,wide.bias,cyclesOf(wide)],[1,3,-3,6]);
  assert.deepEqual([settle(demo,{limits:"on"},wide).bias,settle(demo,{limits:"on"},wide).duration],[0,18]);
  assert.equal(settle(demo,{mission:0},settle(demo,GOOD[0])).contrast,GOOD[0].contrast,"the same assignment again brings nothing");
  assert.deepEqual(read(demo,"?mission=1&limits=off&bias=-2").options.params,{mission:1,limits:"off",bias:-2});
  for(const end of [0,1]){
    const p=settle(demo,{limits:"off",...Object.fromEntries(["contrast","stagger","bias","duration"].map(k=>[k,[demo.params[k].min,demo.params[k].max][end]])),momenta:20,dt:.1});
    const it=run(demo,p);it.advance(.5);assert.ok(Number.isFinite(it.readings.carried)&&Number.isFinite(it.readings.gap));
  }
});
test("its numbers can be saved as a table with a line for each moment",async()=>{
  const {blob}=await film("topological-conveyor",{as:"numbers",params:GOOD[0],fps:10,seed:1});
  const lines=(await blob.text()).trim().split("\n");
  const names=lines.find(l=>l.includes("carried")).split(",");
  for(const name of ["carried","excitation","onA","current","theta"])assert.ok(names.some(n=>n.trim()===name),name);
  near(Number(lines.at(-1).split(",")[names.findIndex(n=>n.trim()==="carried")]),simulate(asPump(settle(demo,GOOD[0]))).q,1e-3);
});
test("on its page: a delivery opens the next assignment, which brings its own settings and limits",async()=>{
  const {parse,settle:lay,run:pass}=await import("../page.mjs");
  const {page}=await import("../../../tools/pages.mjs");
  const {place}=await import("../../../demos/page.js");
  parse(page(demo));
  const view=place(demo,document.querySelector(".demo"));
  try{
    lay([document.querySelector(".demo")]);await pass(3);
    const button=text=>document.querySelectorAll("button").find(e=>e.textContent===text);
    const slider=k=>document.querySelector(`[data-param="${k}"]`);
    const said=()=>document.querySelector(".words").textContent;
    assert.ok(view.playing&&button("Next assignment").disabled);
    for(const k of ["contrast","stagger","duration"]){slider(k).value=String(GOOD[0][k]);slider(k).fire("input");}
    await pass(3);
    button("Run delivery").click();
    await pass(90,()=>/Delivered, for/.test(said()));
    assert.match(said(),/Delivered, for 1\d\d points\. The next assignment is open\./);
    assert.equal(view.readings.won,1);
    assert.equal(button("Next assignment").disabled,false);
    button("Next assignment").click();await pass(3);
    assert.deepEqual([view.params.mission,view.params.contrast,view.params.duration],[1,.22,6]);
    assert.deepEqual([Number(slider("contrast").max),Number(slider("stagger").max),Number(slider("duration").max)],[.45,.7,12]);
    assert.equal(Object.keys(view.shown.frame.records).length,1);
    view.set({mission:2});await pass(3);
    assert.ok(slider("bias").hidden&&!slider("bias").closest("label").hidden&&view.params.bias===.35);
    view.pause();
    // An assignment brings settings, so what is copied has to name any that differ from those, also where they are what the demo starts with.
    view.set({mission:1,contrast:.25});await pass(3);
    assert.match(asPage(view),/params: \{ mission: 1, contrast: 0\.25 \}/);
    assert.deepEqual(settle(demo,{mission:1,contrast:.25}),view.params);
  }finally{view.destroy();}
});
