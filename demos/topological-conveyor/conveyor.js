import { Pump,minimumGap,berryIndex } from "../../js/rice-mele.js";
import { missions,scoreAttempt,limitsOf,counts,tableOf } from "./courier-game.js";

const $=id=>document.getElementById(id),TAU=2*Math.PI;
const keys=["delta","Delta","bias","duration"];
const slider=keys.map($);
const dirs=[...document.querySelectorAll('input[name="direction"]')];
const fmt=(x,n=3)=> (x>=0?"+":"−")+Math.abs(x).toFixed(n);
const pc=x=>(100*Math.max(0,x)).toFixed(2)+"%";
let missionId=0,unlocked=0,run=null,active=false,free=false,raf=0,previous=0,index=0,history=[],best=[];
$("rail").innerHTML=Array.from({length:6},()=>'<div class="cell"><i class="site a"></i><i class="site b"></i></div>').join("")+'<span class="rail-label">SCHEMATIC · A/B occupancy and hopping</span>';
const as=[...document.querySelectorAll(".site.a")],bs=[...document.querySelectorAll(".site.b")];
const params=()=>({...Object.fromEntries(keys.map(id=>[id,Number($(id).value)])),direction:Number(dirs.find(i=>i.checked).value),cycles:free?Number($("cycles").value):missions[missionId].cycles,nk:Number($("nk").value),dt:Number($("dt").value)});
const lock=(yes)=>{
  active=yes;
  const limits=limitsOf(missions[missionId],free);
  [...slider,$("cycles")].forEach(el=>{el.disabled=yes||limits[el.id][0]===limits[el.id][1];});
  ["free","nk","dt"].forEach(id=>$(id).disabled=yes);
  const kept=!yes&&history.length>1;
  $("moment").disabled=$("save").disabled=!kept;$("moment").max=$("moment").value=kept?history.length-1:0;
  $("moment-v").textContent=kept?history.at(-1).t.toFixed(2)+" ℏ/J":"–";
  dirs.forEach(el=>el.disabled=yes);
  $("launch").disabled=yes;
  [...document.querySelectorAll("#mission-choices button")].forEach((el,j)=>el.disabled=yes||j>unlocked);
};
/** Gives the sliders their range. A value outside a narrower one goes to its end. */
function range(){
  const limits=limitsOf(missions[missionId],free);
  for(const [k,[min,max]] of Object.entries(limits)){const v=Number($(k).value);Object.assign($(k),{min,max});$(k).value=Math.min(Math.max(v,min),max);}
}
function choose(n){
  if(n>unlocked||active)return;
  missionId=n;const m=missions[n];cancelAnimationFrame(raf);
  $("mission-number").textContent="ASSIGNMENT "+(n+1)+" / "+missions.length;
  $("mission-name").textContent=m.name;
  $("brief").textContent=m.brief+" Budget "+m.deadline+" ℏ/J; excitation ≤ "+pc(m.maxLoss)+".";
  free=$("free").checked=false;range();
  for(const k of keys)$(k).value=m.initial[k];
  for(const el of dirs)el.checked=Number(el.value)===m.initial.direction;
  $("mission-choices").replaceChildren();
  missions.forEach((_,j)=>{const b=document.createElement("button");b.textContent=(j+1)+(best[j]?" ✓":"");b.className=j===n?"active":"";b.disabled=j>unlocked;b.setAttribute("aria-label","Assignment "+(j+1)+(best[j]?" passed":""));b.onclick=()=>choose(j);$("mission-choices").append(b);});
  reset();
}
function path(points){return points.map(([x,y],i)=>(i?"L":"M")+x.toFixed(2)+","+y.toFixed(2)).join(" ");}
function drawLoop(p,theta){
  const x0=150,y0=104,scale=80/Math.max(2*p.delta,p.Delta+Math.abs(p.bias),.8);
  const xy=(th)=>[x0+2*p.delta*Math.cos(th)*scale,y0-(p.Delta*Math.sin(th)+p.bias)*scale];
  const points=Array.from({length:121},(_,j)=>xy(j*TAU/120*p.direction));
  const at=xy(theta);
  $("loop").innerHTML='<path class="axis" d="M28 104H272M150 15V190"/><text class="tick" x="254" y="119">v−w</text><text class="tick" x="157" y="22">Δz</text><circle class="danger" cx="150" cy="104" r="4"/><path class="loopline" d="'+path(points)+'"/><circle class="point" cx="'+at[0]+'" cy="'+at[1]+'" r="5"/><text class="tick" x="18" y="210">Start: positive dimerization  ·  '+(p.direction>0?"CCW":"CW")+'</text>';
}
function drawTrace(p,upTo=history.length){
  const m=missions[missionId],total=p.duration*p.cycles;
  const top=Math.max(.4,m.target+.2,...history.map(f=>f.q+.15)),bottom=Math.min(-.4,m.target-.2,...history.map(f=>f.q-.15));
  const px=t=>28+244*t/total,py=q=>18+170*(top-q)/(top-bottom);
  const pts=history.slice(0,upTo).map(f=>[px(f.t),py(f.q)]);
  $("trace").innerHTML='<path class="axis" d="M28 18V188H272"/><path class="horizon" d="M28 '+py(0)+'H272"/><path class="targetline" d="M28 '+py(m.target)+'H272"/><text class="tick" x="2" y="'+(py(m.target)-4)+'">'+fmt(m.target,0)+'</text><path class="tracepath" d="'+path(pts)+'"/><text class="tick" x="28" y="208">0</text><text class="tick" x="226" y="208">'+total.toFixed(1)+' ℏ/J</text>';
}
function render(frame,p,upTo){
  $("charge").textContent=fmt(frame.q);$("loss").textContent=pc(frame.excitation);
  $("time").textContent=frame.t.toFixed(1);$("loss-limit").textContent=free?"no limit":"limit "+pc(missions[missionId].maxLoss);
  $("sub").textContent=pc(frame.subA);$("current").textContent=fmt(frame.current);
  const b=p.delta*Math.cos(frame.theta),z=p.Delta*Math.sin(frame.theta)+p.bias;
  $("rail").style.setProperty("--strong",(2+5*(1+b))+"px");
  $("rail").style.setProperty("--weak",(2+5*(1-b))+"px");
  as.forEach(x=>{x.style.setProperty("--occ",frame.subA);x.style.setProperty("--shift",(-z*6)+"px");});
  bs.forEach(x=>{x.style.setProperty("--occ",1-frame.subA);x.style.setProperty("--shift",(z*6)+"px");});
  drawLoop(p,frame.theta);drawTrace(p,upTo);
}
function reset(){
  cancelAnimationFrame(raf);history=[];lock(false);run=null;previous=0;
  $("cycles-v").textContent=$("cycles").value;
  const p=params();keys.forEach(k=>{$(k+"-v").textContent=Number($(k).value).toFixed(k==="duration"?1:2);});
  const gap=minimumGap(p);index=berryIndex(p);
  $("index").textContent=index===null?"undefined":fmt(Math.round(index),0);
  $("gap").textContent=gap.toFixed(3)+" J";
  $("warning").textContent=index===null?"The path crosses a gap closure. Its band index is undefined.":Math.abs(index)<.5?"The loop misses the origin. Adiabatic transport is zero.":!free&&Math.abs(index*p.cycles-missions[missionId].target)>.1?"The loop winds the wrong way for this delivery.":gap<.65?"Narrow gap: allow more time or enlarge the loop.":"Gapped route. Try a fast run, then improve it.";
  const f=new Pump(p).frame();history=[f];render(f,p);
  $("run-status").textContent="READY";
  $("next").hidden=true;
  $("result").className="result";$("result").innerHTML="<b>Plan your route.</b><p>Enclose the origin, set orientation, and choose the shortest cycle that avoids excessive excitation.</p>";
}
function finish(){
  const p=run.p,f=run.frame(),m=missions[missionId],s=scoreAttempt(m,p,f);
  lock(false);
  if(!counts(p,free)){
    $("run-status").textContent="EXPERIMENT";$("result").className="result";
    $("result").innerHTML="<b>Transported "+fmt(f.q)+"</b><p>"+pc(f.excitation)+" ends up in the upper band."+(free?" Outside the assignment's limits nothing is scored.":" Calculated more coarsely than usual, it does not count as a delivery.")+"</p>";
    return;
  }
  $("run-status").textContent=s.success?"DELIVERED":"TRY AGAIN";
  const r=$("result");r.className="result "+(s.success?"win":"fail");
  if(s.success){
    best[missionId]=Math.max(best[missionId]||0,s.score);
    unlocked=Math.min(missions.length-1,Math.max(unlocked,missionId+1));
    r.innerHTML="<b>Delivered · "+s.score+" points</b><p>Best "+best[missionId]+". "+(missionId===missions.length-1?"All assignments complete. Replay to beat your score.":"Next assignment unlocked.")+"</p>";
    $("next").hidden=missionId===missions.length-1;
    [...$("mission-choices").children].forEach((b,j)=>{b.disabled=j>unlocked;b.textContent=(j+1)+(best[j]?" ✓":"");});
  }else{
    const reasons=[];
    if(!s.checks.charge)reasons.push("transport error "+s.error.toFixed(3)+" > "+m.tolerance.toFixed(2));
    if(!s.checks.loss)reasons.push("excitation "+pc(f.excitation)+" > "+pc(m.maxLoss));
    if(!s.checks.deadline)reasons.push("deadline exceeded");
    r.innerHTML="<b>Not delivered</b><p>"+reasons.join("; ")+". Change the loop shape, direction or duration and retry.</p>";
  }
}
function animate(now){
  if(!active)return;if(!previous)previous=now;
  const elapsed=Math.min(.06,(now-previous)/1000);previous=now;
  const speed=Number($("speed").value)*run.end/(run.p.cycles===1?4.2:6.5),target=Math.min(run.end,(run.target??0)+elapsed*speed);run.target=target;
  // Fixed solver steps; wall-clock frame rate does not change the integration grid.
  while(run.t+run.p.dt<=target+1e-10&&run.end-run.t>1e-10)run.step(Math.min(run.p.dt,run.end-run.t));
  if(target>=run.end&&run.end-run.t>1e-10)run.step(run.end-run.t);
  const f=run.frame();history.push(f);render(f,run.p);
  if(run.end-run.t<1e-8)finish();else raf=requestAnimationFrame(animate);
}
function launch(){
  cancelAnimationFrame(raf);const p=params();run=new Pump(p);history=[run.frame()];previous=0;lock(true);
  $("run-status").textContent="IN TRANSIT";$("next").hidden=true;$("result").className="result";
  $("result").innerHTML="<b>Evolution running…</b><p>Watch the solid line approach the dashed target; the upper-band population measures departure from adiabaticity.</p>";
  render(history[0],run.p);if(matchMedia("(max-width: 840px)").matches)$("instrument").scrollIntoView({block:"start",behavior:"instant"});raf=requestAnimationFrame(animate);
}
slider.forEach(el=>el.addEventListener("input",()=>{if(!active)reset();}));
dirs.forEach(el=>el.addEventListener("change",()=>{if(!active)reset();}));
$("free").addEventListener("change",()=>{
  free=$("free").checked;range();
  if(!free)$("cycles").value=missions[missionId].cycles;
  reset();
});
$("cycles").addEventListener("input",()=>{if(!active)reset();});
["nk","dt"].forEach(id=>$(id).addEventListener("change",()=>{if(!active)reset();}));
$("moment").addEventListener("input",()=>{
  if(active||!run)return;
  const i=Number($("moment").value),f=history[i];
  render(f,run.p,i+1);$("moment-v").textContent=f.t.toFixed(2)+" ℏ/J";
});
$("save").addEventListener("click",()=>{
  if(!run)return;
  const link=Object.assign(document.createElement("a"),{href:URL.createObjectURL(new Blob([tableOf(run.p,history)],{type:"text/csv"})),download:"topological-conveyor.csv"});
  link.click();setTimeout(()=>URL.revokeObjectURL(link.href),10000);
});
$("launch").addEventListener("click",launch);$("reset").addEventListener("click",reset);
$("next").addEventListener("click",()=>choose(Math.min(missions.length-1,missionId+1)));
choose(0);
