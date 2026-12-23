import {test} from "node:test";
import assert from "node:assert/strict";
import {Pump,simulate,berryIndex,idealIndex,minimumGap} from "../../js/rice-mele.js";
import {counts,limitsOf,missions,scoreAttempt,tableOf,usual,wide} from "../../demos/topological-conveyor/courier-game.js";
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
test("all three missions are possible, fail and pass on simulated outcomes, and scoring rewards valid rush",()=>{
  const pass=[{delta:.55,Delta:1,bias:0,duration:16,direction:1},{delta:.45,Delta:.7,bias:0,duration:12,direction:-1},{delta:.45,Delta:.8,bias:.35,duration:20,direction:1}];
  missions.forEach((m,i)=>{
    const bad={...m.initial,cycles:m.cycles},good={...pass[i],cycles:m.cycles};
    assert.equal(scoreAttempt(m,bad,simulate(bad)).success,false);
    assert.equal(scoreAttempt(m,good,simulate(good)).success,true);
  });
});
test("input and time guards, deterministic fixed steps",()=>{
  assert.throws(()=>new Pump({nk:0}),RangeError);assert.throws(()=>new Pump({duration:Infinity}),RangeError);
  const p=new Pump();assert.throws(()=>p.step(-1),RangeError);assert.throws(()=>p.advance(NaN),RangeError);
  p.advance(10);assert.ok(p.frame().normError<1e-11);p.advance(1e6);near(p.t,p.end,1e-10);
});
test("the advanced part: an assignment keeps its limits, wide ones are all valid, and only a run as fine as usual counts",()=>{
  for(const m of missions){
    const own=limitsOf(m,false);
    assert.deepEqual([own.delta[1],own.Delta[1],own.duration[1]*m.cycles,own.cycles],[m.deltaMax,m.DeltaMax,m.deadline,[m.cycles,m.cycles]]);
    for(const [k,[min,max]] of Object.entries(own))assert.ok(min>=wide[k][0]&&max<=wide[k][1],k);
    for(const k of ["delta","Delta","bias","duration"])assert.ok(m.initial[k]>=own[k][0]&&m.initial[k]<=own[k][1],k);
  }
  for(const end of [0,1]){
    const p={...Object.fromEntries(Object.entries(limitsOf(missions[0],true)).map(([k,v])=>[k,v[end]])),direction:1,nk:20,dt:.1};
    const pump=new Pump(p);pump.advance(.5);assert.ok(Number.isFinite(pump.frame().q)&&Number.isFinite(minimumGap(p)));
  }
  assert.ok(counts(usual,false)&&counts({nk:320,dt:.0125},false));
  assert.ok(!counts(usual,true)&&!counts({nk:40,dt:.025},false)&&!counts({nk:80,dt:.05},false));
});
test("a run as a table has a line for each moment and the numbers of the last one",()=>{
  const run=new Pump({duration:4,nk:20,dt:.1}),history=[run.frame()];
  for(let i=0;i<8;i++)history.push(run.advance(.5));
  const [first,names,...rows]=tableOf(run.p,history).trimEnd().split("\n");
  assert.match(first,/^# .*delta = 0.65, Delta = 1.15.*nk = 20, dt = 0.1$/);
  assert.equal(names.split(",").length,6);
  assert.equal(rows.length,9);
  const last=rows.at(-1).split(",").map(Number);
  near(last[0],4,1e-9);near(last[2],run.frame().q,1e-9);near(last[3],run.frame().excitation,1e-9);
});
