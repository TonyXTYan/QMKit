// Matched CPU benchmark; independent references. See README.md.
import { readFileSync, existsSync } from "node:fs";
import { join, dirname } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { execSync } from "node:child_process";
import { cpus, platform, release, arch } from "node:os";
import { performance } from "node:perf_hooks";

const ROOT = join(dirname(fileURLToPath(import.meta.url)),"..","..");
const track=process.argv[2] ?? "qmkit.js", repeats=Number(process.argv[3] ?? 5), warmups=Number(process.argv[4] ?? 2);
if (!["qmkit.js","wasm"].includes(track) || !Number.isInteger(repeats) || repeats < 1 || !Number.isInteger(warmups) || warmups < 1)
  throw Error("usage: node benchmark.mjs [qmkit.js|wasm] [repeats] [warmups]");
let qm;
if (track==="qmkit.js") qm=await import(pathToFileURL(join(ROOT,"js/qmkit.js")));
else {
  const wasmPath=join(ROOT,"rust/target/wasm32-unknown-unknown/release/qmkit_wasm.wasm");
  if (!existsSync(wasmPath)) throw Error("Build the pinned WASM target first; see README.");
  const { load }=await import(pathToFileURL(join(ROOT,"rust/qmkit-wasm/js/qmkit_wasm.js")));
  qm=await load(readFileSync(wasmPath));
}
const rows=[];
const median=a=>{ const s=[...a].sort((x,y)=>x-y); const h=s.length>>1; return s.length%2?s[h]:(s[h-1]+s[h])/2; };
const zero=n=>new Float64Array(n);
function measure(caseName,params,run,metrics) {
  for(let i=0;i<warmups;i++) run();
  let out, samples=[];
  for(let i=0;i<repeats;i++){const start=performance.now();out=run();samples.push(performance.now()-start);}
  const row={case:caseName,params,samples_ms:samples,median_ms:median(samples),min_ms:Math.min(...samples),...metrics(out)};
  if(![row.median_ms,row.error,row.invariant_error].every(Number.isFinite)) throw Error("nonfinite "+caseName);
  rows.push(row);
}

// Independent infinite-line complex Gaussian, in hbar=m=1 with initial phase k(x-x0).
function gaussian(x,t,sigma,x0,k) {
  const q=t/(2*sigma*sigma), mag=Math.hypot(1,q), angle=Math.atan(q);
  const scale=(2*Math.PI*sigma*sigma)**(-.25)/Math.sqrt(mag);
  const re=zero(x.length),im=zero(x.length);
  for(let i=0;i<x.length;i++){
    const z=(x[i]-x0-k*t)**2/(4*sigma*sigma);
    const r=scale*Math.exp(-z/(1+q*q));
    const ph=z*q/(1+q*q)-angle/2+k*(x[i]-x0-k*t/2);
    re[i]=r*Math.cos(ph);im[i]=r*Math.sin(ph);
  }
  return {re,im};
}
function product(a,b){
  const re=zero(a.re.length*b.re.length),im=zero(re.length);
  for(let i=0,q=0;i<a.re.length;i++)for(let j=0;j<b.re.length;j++,q++){
    re[q]=a.re[i]*b.re[j]-a.im[i]*b.im[j];im[q]=a.re[i]*b.im[j]+a.im[i]*b.re[j];
  }return {re,im};
}
function waveMetrics(value,exact,weight){
  let err=0,norm=0;
  for(let i=0;i<value.re.length;i++){err+=(value.re[i]-exact.re[i])**2+(value.im[i]-exact.im[i])**2;norm+=value.re[i]**2+value.im[i]**2;}
  return {error_kind:"weighted_l2_complex",error:Math.sqrt(err*weight),invariant_kind:"abs(norm_squared-1)",invariant_error:Math.abs(norm*weight-1)};
}

for(const n of [64,128,256,512,1024]){
  const g=qm.Grid.periodic({n,length:32}),psi0=gaussian(g.x,0,.6,-4,5),exact=gaussian(g.x,1,.6,-4,5),V=zero(n);
  measure("free1d",{n,dt:.01,steps:100},()=>qm.evolve1d.splitStep({grid:g,V,dt:.01}).step(psi0,100),v=>waveMetrics(v,exact,g.dx));
}
{
  const g=qm.Grid.periodic({n:512,length:20}),V=g.x.map(x=>.5*x*x);
  const re=g.x.map(x=>Math.PI**(-.25)*Math.exp(-x*x/2)),psi0={re,im:zero(512)};
  const exact={re:re.map(v=>v*Math.cos(1)),im:re.map(v=>-v*Math.sin(1))};
  for(const steps of [10,20,40,80,160]){
    const dt=2/steps;
    measure("harmonic1d_time",{n:512,dt,steps},()=>qm.evolve1d.splitStep({grid:g,V,dt}).step(psi0,steps),v=>waveMetrics(v,exact,g.dx));
  }
}
for(const n of [32,64,128,256]){
  const g=qm.Grid2D.periodic({n:[n,n],length:[24,24]}),V=zero(n*n);
  const psi0=product(gaussian(g.x,0,.7,-3,2),gaussian(g.y,0,.8,1,-1));
  const exact=product(gaussian(g.x,1,.7,-3,2),gaussian(g.y,1,.8,1,-1));
  measure("free2d",{n,dt:.025,steps:40},()=>qm.evolve2d.splitStep({grid:g,V,dt:.025}).step(psi0,40),v=>waveMetrics(v,exact,g.dA));
}
function eigMetrics(out,cont,disc,weight){
  let invariant=0;
  for(let i=0;i<out.states.length;i++)for(let j=0;j<out.states.length;j++){
    const a=out.states[i],b=out.states[j];let s=0;
    for(let k=0;k<a.length;k++) s+=a[k]*b[k];
    invariant=Math.max(invariant,Math.abs(s*weight-(i===j?1:0)));
  }
  const err=(values,ref)=>Math.max(...values.map((v,i)=>Math.abs(v/ref[i]-1)));
  return {error_kind:"max_relative_continuum_energy",error:err(out.energies,cont),stencil_error:err(out.energies,disc),
          invariant_kind:"max_abs_orthonormality_error",invariant_error:invariant};
}
for(const n of [63,127,255,511,1023]){
  const g=qm.Grid.dirichlet({n,xMin:0,xMax:1}),V=zero(n),levels=[1,2,3];
  const E=levels.map(k=>(Math.PI*k)**2/2),Ed=levels.map(k=>2*Math.sin(Math.PI*k/(2*(n+1)))**2/g.dx**2);
  measure("eigen1d_box",{n,count:3},()=>qm.solve1d.eigen({grid:g,V,count:3}),v=>eigMetrics(v,E,Ed,g.dx));
}
for(const n of [12,24,48,72]){
  const g=qm.Grid2D.periodic({n:[n,n],length:[3,2]}),V=zero(n*n);
  const levels=Array.from({length:n-1},(_,i)=>i+1),sort=(a,b)=>a-b;
  const E=levels.flatMap(i=>levels.map(j=>((Math.PI*i/3)**2+(Math.PI*j/2)**2)/2)).sort(sort).slice(0,6);
  const Ed=levels.flatMap(i=>levels.map(j=>2*Math.sin(Math.PI*i/(2*n))**2/g.dx**2+2*Math.sin(Math.PI*j/(2*n))**2/g.dy**2)).sort(sort).slice(0,6);
  measure("eigen2d_box",{n,count:6},()=>qm.solve2d.eigen({grid:g,V,count:6}),v=>eigMetrics(v,E,Ed,g.dA));
}
{
  const a=1.3,energies=Array.from({length:20},()=>[.2,.8,1,1+1e-10,1.2,4]).flat();
  const expected=energies.map(E=>{const z=E-1;if(z===0)return 1/(1+a*a/2);const w=Math.sqrt(2*Math.abs(z))*a,v=z<0?Math.sinh(w):Math.sin(w);return 1/(1+v*v/(4*E*Math.abs(z)));});
  measure("rectangular_barrier",{energies:energies.length,height:1,width:a},()=>{
    const b=qm.scatter.piecewise({edges:[0,a],V:[0,1,0]});
    return energies.map(E=>b.solve(E));
  },out=>({error_kind:"max_abs_transmission_error",error:Math.max(...out.map((s,i)=>Math.abs(s.T-expected[i]))),
          invariant_kind:"max_abs(T+R-1)",invariant_error:Math.max(...out.map(s=>Math.abs(s.T+s.R-1)))}));
}
const P_REF=.88335341101115;
for(const step of [.1,.05,.025,.0125,.00625]){
  measure("bragg_square",{order:1,rabi:4,width:.8,offset:.13,step},()=>qm.bragg.pulse({order:1,rabi:4,width:.8,shape:"square",step}).amplitudes(.13),out=>{
    const i=Array.from(out.orders).indexOf(1),probs=out.re.map((r,i)=>r*r+out.im[i]*out.im[i]);
    return {error_kind:"abs_transfer_probability_error",error:Math.abs(probs[i]-P_REF),transfer:probs[i],
        invariant_kind:"abs(sum_probability-1)",invariant_error:Math.abs(probs.reduce((a,b)=>a+b,0)-1)};
  });
}
const getText=p=>{try{return readFileSync(p,"utf8").trim();}catch{return null;}};
let revision=null;try{revision=execSync("git rev-parse HEAD",{cwd:ROOT,stdio:["ignore","pipe","ignore"]}).toString().trim();}catch{}
console.log(JSON.stringify({schema:1,track,source_revision:revision,runtime:process.version,platform:[platform(),release(),arch()].join(" "),
  cpu:cpus()[0]?.model??null,cpu_quota:getText("/sys/fs/cgroup/cpu.max"),affinity:getText("/proc/self/status")?.match(/^Cpus_allowed_list:\s*(.+)$/m)?.[1]??null,warmups,repeats,rows},null,2));

