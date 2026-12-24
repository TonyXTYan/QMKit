// Independent analytic reference tests for the continuous Fourier/free-flight instrument.
import {test} from "node:test";
import assert from "node:assert/strict";
import {Grid2D} from "../../../js/qmkit.js";
import {freeFlight} from "../../../js/free-flight.js";
import demo,{FlightRun,prepare} from "../../../demos/fourier-flight.js";
import {defaults} from "../../../demos/kit/define.js";
import {still} from "../../../demos/kit/still.js";
import {themes} from "../../../demos/kit/style.js";
const PI=Math.PI, err=(a,b)=>Math.abs(a-b);
function packet(g,{sigma=.9,x0=.3,y0=-.7,kx=1.1,ky=-.4}={}){
  const re=new Float64Array(g.size),im=new Float64Array(g.size);
  for(let i=0,q=0;i<g.nx;i++)for(let j=0;j<g.ny;j++,q++){
    const x=g.x[i],y=g.y[j],a=Math.exp(-((x-x0)**2+(y-y0)**2)/(4*sigma*sigma))/(Math.sqrt(2*PI)*sigma);
    re[q]=a*Math.cos(kx*x+ky*y);im[q]=a*Math.sin(kx*x+ky*y);
  }return {re,im};
}
function probability(w){return Float64Array.from(w.re,(v,q)=>v*v+w.im[q]*w.im[q]);}
function maxError(a,b){return a.reduce((v,x,i)=>Math.max(v,err(x,b[i])),0);}
test("2D Fourier agrees with independent quadrature (odd/rectangular/offset grid), inverse and parseval",()=>{
  const g=Grid2D.periodic({n:[7,8],length:[5,4],center:[.2,-.6]});
  const wave=packet(g),re0=wave.re.slice(),im0=wave.im.slice(),phi=freeFlight.toK2d(g,wave);
  for(let i=0,q=0;i<g.nx;i++)for(let j=0;j<g.ny;j++,q++){
    let a=0,b=0;for(let l=0,p=0;l<g.nx;l++)for(let k=0;k<g.ny;k++,p++){
      const th=-(g.gx.k[i]*g.x[l]+g.gy.k[j]*g.y[k]),c=Math.cos(th),s=Math.sin(th);
      a+=(wave.re[p]*c-wave.im[p]*s)*g.dA/(2*PI);
      b+=(wave.re[p]*s+wave.im[p]*c)*g.dA/(2*PI);
    }
    assert.ok(err(phi.re[q],a)<2e-14&&err(phi.im[q],b)<2e-14);
  }
  assert.deepEqual(wave.re,re0);assert.deepEqual(wave.im,im0);
  const back=freeFlight.fromK2d(g,phi);
  assert.ok(maxError(back.re,re0)<2e-14&&maxError(back.im,im0)<2e-14);
  const n=probability(phi).reduce((s,v)=>s+v,0)*g.gx.dk*g.gy.dk;
  assert.ok(err(n,g.norm(wave)**2)<2e-14);
});
test("analytic spectral phase of a plane wave, arbitrary m and ħ, negative time reversal",()=>{
  const g=Grid2D.periodic({n:32,length:12});
  const kx=g.gx.k[19],ky=g.gy.k[14],m=2.2,hbar=.7,t=3.4;
  const wave={re:new Float64Array(g.size),im:new Float64Array(g.size)};
  for(let i=0,q=0;i<g.nx;i++)for(let j=0;j<g.ny;j++,q++){
    const a=kx*g.x[i]+ky*g.y[j];wave.re[q]=Math.cos(a)/12;wave.im[q]=Math.sin(a)/12;
  }
  const flight=freeFlight.twoD({grid:g,psi:wave,m,hbar}), out=flight.at(t);
  const ph=-hbar*t*(kx*kx+ky*ky)/(2*m);
  for(let q=0;q<g.size;q++){
    assert.ok(err(out.re[q],wave.re[q]*Math.cos(ph)-wave.im[q]*Math.sin(ph))<1e-13);
    assert.ok(err(out.im[q],wave.re[q]*Math.sin(ph)+wave.im[q]*Math.cos(ph))<1e-13);
  }
  const back=freeFlight.twoD({grid:g,psi:out,m,hbar}).at(-t);
  assert.ok(maxError(wave.re,back.re)<1e-13);
  assert.ok(err(g.norm(out),1)<1e-13);
});
test("Gaussian free-flight density and centre agree with closed form in both representations",()=>{
  const g=Grid2D.periodic({n:128,length:32}),sigma=.9,x0=.3,y0=-.7,kx=1.1,ky=-.4,m=1.7,hbar=.8;
  const f=freeFlight.twoD({grid:g,psi:packet(g,{sigma,x0,y0,kx,ky}),m,hbar});
  for(const t of [.8,12,60]){
    const s=hbar*t/m,d=t===.8?{wave:f.at(t),x:g.x,y:g.y,dx:g.dx,dy:g.dy}:f.detector(t);
    const variance=sigma*sigma+(s/(2*sigma))**2,actual=probability(d.wave);
    let tv=0;
    for(let i=0,q=0;i<g.nx;i++)for(let j=0;j<g.ny;j++,q++){
      const expected=Math.exp(-((d.x[i]-x0-s*kx)**2+(d.y[j]-y0-s*ky)**2)/(2*variance))/(2*PI*variance);
      tv+=err(actual[q],expected)*d.dx*d.dy/2;
    }
    assert.ok(tv<1e-8,`Gaussian TV at t=${t}: ${tv}`);
    assert.ok(err(actual.reduce((s,v)=>s+v,0)*d.dx*d.dy,1)<1e-11);
  }
});
test("displacement leaves momentum density unchanged; phase ramps shift it by discrete bins",()=>{
  const g=Grid2D.periodic({n:128,length:32}),dk=g.gx.dk;
  const a=probability(freeFlight.toK2d(g,packet(g,{x0:0,y0:0,kx:0,ky:0})));
  const b=probability(freeFlight.toK2d(g,packet(g,{x0:2,y0:-3,kx:0,ky:0})));
  const c=probability(freeFlight.toK2d(g,packet(g,{x0:0,y0:0,kx:3*dk,ky:-2*dk})));
  assert.ok(maxError(a,b)<1e-12);
  for(let i=0,q=0;i<g.nx;i++)for(let j=0;j<g.ny;j++,q++)
    assert.ok(err(c[q],a[((i-3+g.nx)%g.nx)*g.ny+((j+2)%g.ny)])<1e-12);
});
test("portrait really comes from inverse Fourier and the detector approaches it with flight time",()=>{
  const g=Grid2D.periodic({n:128,length:32}),wave=prepare(g,"portrait"),phi=freeFlight.toK2d(g,wave);
  assert.ok(phi.im.reduce((s,v)=>Math.max(s,Math.abs(v)),0)<1e-12,"zero prescribed spectral phase");
  const run=new FlightRun(defaults(demo));
  run.seek(2);const early=run.frame();
  run.seek(100);const late=run.frame();
  assert.ok(late.score>early.score&&late.score>.95,`early ${early.score}, late ${late.score}`);
  assert.ok(err(late.norm,1)<1e-11);
  run.mark();run.paint("momentum","erase",[0,0],[.5,.4],.15,0);
  assert.equal(run.t,0);assert.ok(maxError(run.phi.re,phi.re)>1e-4);
  run.undo();assert.ok(maxError(run.phi.re,phi.re)<1e-12);
  assert.match(still(demo,{width:640,height:360,time:100}),/<svg/);
});
test("late in the flight the detector's wave without its spreading factor is the momentum wave, phase and all",()=>{
  const g=Grid2D.periodic({n:128,length:32}),wave=prepare(g,"vortex"),f=freeFlight.twoD({grid:g,psi:wave}),k=f.spectrum();
  const off=t=>{const {phi,densityK}=f.detector(t);assert.ok(maxError(probability(phi),densityK)<1e-14);return Math.max(maxError(phi.re,k.re),maxError(phi.im,k.im));};
  assert.ok(off(2000)<2e-3);assert.ok(Math.abs(off(1000)/off(2000)-2)<.05,"and it closes in as 1/t");
});
test("a press lands on the sample that is drawn under it, at any magnification",()=>{
  const { hand }=demo.pictures.stage, params={...defaults(demo),scene:"gaussian",tool:"erase",brush:.02};
  for(const [zoom,spread,plane] of [[1,1,0],[4,1,0],[1,4,1]]){
    const run=new FlightRun(params),at=[],view={hold(){},act(name,...a){if(name==="paint")at.push(a);}};
    const state={frame:run.frame(),params:{...params,zoom,spread},w:1000,h:500,keep:{}};
    // Three planes of 312 points with 16 between them; the middle of a plane is the corner between four samples.
    const s=312,x=16+plane*(s+16),y=50+Math.max(23,(450-s)/2);
    assert.equal(hand.down({x:x+s/2+1e-6,y:y+s/2-1e-6},state,view),true);
    const [where,,[a,b]]=at[0],step=plane?state.frame.dk:state.frame.dx;
    assert.equal(where,["position","momentum"][plane]);
    assert.ok(err(a,-step/2)<1e-4&&err(b,-step/2)<1e-4,`${a}, ${b}`);
  }
});
test("what was painted outlives the flight and Start again, and only Reload preset takes it away",()=>{
  assert.equal(demo.clock.rest,null);
  const run=new FlightRun({...defaults(demo),scene:"gaussian"}),before=run.phi.re.slice();
  run.mark();run.paint("momentum","amp",[3,3],[5,3],1,0);const painted=run.phi.re.slice();
  run.advance(1000);assert.equal(run.t,run.end);
  run[demo.again.act]();assert.equal(run.t,0);assert.deepEqual(run.phi.re,painted);
  run.undo();assert.ok(maxError(run.phi.re,before)<1e-12);
  run.paint("momentum","amp",[3,3],[5,3],1,0);run.reload();assert.ok(maxError(run.phi.re,before)<1e-12);
});
test("a magnification between two choices, as a slide passes through, still draws the wave",()=>{
  const light=(params)=>{let sum=0;const c=new Proxy({},{get:()=>()=>{},set:()=>true});
    const doc=globalThis.document;globalThis.document={createElement:()=>({getContext:()=>({createImageData:(w,h)=>({data:new Uint8ClampedArray(4*w*h)}),putImageData:i=>{for(let p=0;p<i.data.length;p+=4)sum+=i.data[p];}})})};
    try{demo.pictures.stage.still(c,{frame:new FlightRun(params).frame(),params,w:900,h:400,keep:{},still:true,theme:themes.dark});}finally{globalThis.document=doc;}
    return sum;};
  const at=(zoom,spread)=>light({...defaults(demo),scene:"gaussian",zoom,spread});
  assert.ok(at(1.5,1)>at(1,1)*.9&&at(3,2.7)>at(4,2)*.5,"no plane goes black");
});
test("without a pointer a brush paints by keys, and the arrows are for the time while there is none",()=>{
  const { hand }=demo.pictures.stage, run=new FlightRun({...defaults(demo),scene:"gaussian"}), params={...run.params,tool:"erase",brush:.1}, said=[];
  const view={hold:on=>said.push(on),step:n=>said.push(n),act:(name,...a)=>run[name](...a)};
  const keep={}, press=key=>hand.key(key,{frame:run.frame(),params,w:1000,h:500,keep},view);
  const middle=()=>{const n=run.grid.nx;return Math.hypot(run.initial.re[(n/2)*n+n/2],run.initial.im[(n/2)*n+n/2]);};
  press("ArrowRight");assert.deepEqual(said.splice(0),[1]);
  assert.equal(press("x"),false);
  for(const key of ["1","ArrowRight","ArrowLeft"])assert.equal(press(key),true);
  assert.equal(run.past.length,0,"it only moves until it is put down");
  const before=middle();
  for(const key of [" ","ArrowUp","ArrowUp"," "])press(key);
  assert.equal(run.past.length,1,"one stroke, one step back");
  assert.ok(middle()<.1*before&&keep.brush.at[1]>0);
  run.undo();assert.ok(err(middle(),before)<1e-12);
  press("2");assert.deepEqual([keep.brush.plane,keep.brush.at],["momentum",[0,0]]);
  press("Escape");press("ArrowLeft");assert.equal(said.at(-1),-1);
  press("1");press(" ");hand.lift(null,{keep},view);assert.deepEqual([keep.brush,said.at(-1)],[null,false],"a picture that is left holds nothing");
});
