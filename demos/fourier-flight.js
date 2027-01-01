// A hands-on Fourier instrument: draw one complex field, watch its conjugate plane, then release it.
import { freeFlight } from "../js/free-flight.js";
import { qm } from "./kit/qm.js";
import { portrait } from "./parts/fourier-portrait.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, disc, pixels, polyline, percent } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { photo } from "./kit/style.js";
import { HUES, hues, level } from "./kit/plain.js";
import { ANY } from "./parts/units.js";

const { PI, sin, cos, atan2, hypot, sqrt, exp, max, min } = Math;
export const FLIGHT = { n: 128, length: 32, end: 100 };
const scenes = [["portrait","Schrödinger portrait"],["gaussian","Gaussian"],["two","Two spots"],["vortex","Vortex"],["grating","Grating"]];
const fields = [["amp","Paint amplitude"],["phase","Paint phase"],["erase","Erase"]];
const clone = ({re,im}) => ({re:Float64Array.from(re),im:Float64Array.from(im)});
const density = ({re,im}) => Float64Array.from(re,(v,q)=>v*v+im[q]*im[q]);
const peak = (a) => a.reduce((x,y)=>max(x,y),0);
const box = (v,a,b)=>max(a,min(b,v));

/** Deterministic presets. The portrait's luminance specifies momentum density, not position density. */
export function prepare(grid, scene) {
  const re = new Float64Array(grid.size), im = new Float64Array(grid.size);
  if (scene === "portrait") {
    // The coherent zero-phase spectrum is inverse transformed, not a painted initial Gaussian.
    const { width, height, values } = portrait;
    const left = Math.floor((grid.nx-width)/2), bottom = Math.floor((grid.ny-height)/2);
    if (left < 0 || bottom < 0) throw new RangeError("portrait requires the lab's sampling grid");
    for (let y=0;y<height;y++) for (let x=0;x<width;x++) {
      re[(x+left)*grid.ny + (height-1-y+bottom)] = sqrt(values[y*width+x]/255);
    }
    return grid.normalize(freeFlight.fromK2d(grid,{re,im}));
  }
  for(let i=0,q=0;i<grid.nx;i++) for(let j=0;j<grid.ny;j++,q++) {
    const x=grid.x[i], y=grid.y[j], r2=x*x+y*y, g=exp(-r2/6);
    if(scene==="two") re[q]=exp(-((x-3)**2+y*y)/2)+exp(-((x+3)**2+y*y)/2);
    else if(scene==="vortex") { re[q]=x*g; im[q]=y*g; }
    else if(scene==="grating") re[q]=g*(1+cos(3*x))*(1+cos(3*y));
    else re[q]=g;
  }
  return grid.normalize({re,im});
}
export class FlightRun {
  t=0; past=[];
  constructor(params) {
    this.params=params; this.end=params.span??FLIGHT.end;
    this.grid=qm.Grid2D.periodic({n:params.detail??FLIGHT.n,length:FLIGHT.length});
    this.prepare();
  }
  /** The preset as it was. What was painted goes into the undo. */
  reload() {
    this.mark();
    this.prepare();
  }
  prepare() {
    this.initial=prepare(this.grid,this.params.scene);
    this.rebuild(); this.t=0;
  }
  rebuild() {
    this.flight=freeFlight.twoD({grid:this.grid,psi:this.initial});
    this.phi=this.flight.spectrum();
    this.momentum=density(this.phi);
    this.source=density(this.initial);
    // Boundary bands are diagnostics, not a proof of absence of aliasing.
    const n=this.grid.nx, margin=Math.floor(n/10), dk=this.grid.gx.dk;
    let edge=0, high=0;
    for(let i=0,q=0;i<n;i++)for(let j=0;j<n;j++,q++){
      if(i<margin||j<margin||i>=n-margin||j>=n-margin) {
        edge+=this.source[q]*this.grid.dA; high+=this.momentum[q]*dk*dk;
      }
    }
    this.edge=edge; this.high=high;
  }
  /** How long it flies changes nothing about the wave. Another preset takes its place, and the undo brings it back. */
  set(params,changed){
    if(changed.some(k=>k!=="span"&&k!=="scene"))return false;
    this.params=params; this.end=params.span; this.t=min(this.t,this.end);
    if(changed.includes("scene"))this.reload();
    return true;
  }
  rewind(){ this.t=0; }
  seek(t){ this.t=box(t,0,this.end); }
  advance(by){ this.seek(this.t+by); }
  mark(){this.past.push(clone(this.initial)); if(this.past.length>30)this.past.shift();}
  undo(){if(this.past.length){this.initial=this.past.pop();this.rebuild();this.t=0;}}
  paint(plane,tool,from,to,radius,angle){
    const g=this.grid, wave=clone(plane==="position"?this.initial:this.phi);
    const axes=plane==="position"?[g.x,g.y]:[g.gx.k,g.gy.k], width=2*radius;
    const A= sqrt(peak(density(wave)))||1;
    const [ax,ay]=from,[bx,by]=to, dx=bx-ax,dy=by-ay, d2=dx*dx+dy*dy;
    for(let i=0,q=0;i<g.nx;i++) for(let j=0;j<g.ny;j++,q++){
      const x=axes[0][i],y=axes[1][j];
      const t=d2?box(((x-ax)*dx+(y-ay)*dy)/d2,0,1):0;
      const d=hypot(x-ax-t*dx,y-ay-t*dy)/width;
      if(d>=1)continue;
      const w=(1-d*d)**2, a=hypot(wave.re[q],wave.im[q]), p=atan2(wave.im[q],wave.re[q]);
      if(tool==="phase"){
        // Blend along the shorter arc and preserve local modulus.
        const ph=p+w*atan2(sin(angle-p),cos(angle-p));
        wave.re[q]=a*cos(ph);wave.im[q]=a*sin(ph);
      }else{
        const v=(1-w)*a+w*(tool==="erase"?0:A);
        wave.re[q]=v*cos(p);wave.im[q]=v*sin(p);
      }
    }
    const next=plane==="position"?wave:freeFlight.fromK2d(g,wave);
    if(g.norm(next)<1e-15)return;
    this.initial=g.normalize(next);this.rebuild();this.t=0;
  }
  frame(){
    const g=this.grid, t=this.t, dk=g.gx.dk, switchAt=g.dx/dk;
    let wave, drawn, shown, spacing, coords, score=null;
    if(t<switchAt){
      wave=drawn=this.flight.at(t);
      shown=density(wave); spacing=g.dx;coords="periodic";
    }else{
      const d=this.flight.detector(t);
      wave=d.wave; drawn=d.phi; shown=density(wave);spacing=d.dx;coords="scaled";
      // Both densities use the same d²k measure; overlap = 1 - total variation.
      let distance=0;for(let q=0;q<g.size;q++)distance+=Math.abs(d.densityK[q]-this.momentum[q])*dk*dk/2;
      score=box(1-distance,0,1);
    }
    const norm=shown.reduce((s,v)=>s+v,0)*spacing*spacing;
    return {end:this.end,initial:this.initial,phi:this.phi,wave,drawn,n:g.nx,dx:g.dx,dk,spacing,t,coords,score,norm,edge:this.edge,high:this.high,undo:this.past.length};
  }
}

// Large square planes, same x/y orientation. The detector zooms to its physical extent.
// Three in a row, or position and momentum side by side over the detector, whichever leaves them larger.
function layout({w,h,room=0,head=0,still=false}) {
  if(!still)head+=50;
  const H=max(80,h-room-head), gap=16, labelled=42, top=23, last=14; // the detector has one more line under it
  const two=min((w-gap*3)/2,(H-2*labelled-gap-last)/2), three=min((w-4*gap)/3,H-labelled-last), narrow=two>three;
  const s=max(32,two,three);
  if(narrow){
    const x=(w-2*s-gap)/2,y=head+max(top,(H-(2*s+2*labelled+gap+last))/2+top);
    return [{x,y,s,plane:"position"},{x:x+s+gap,y,s,plane:"momentum"},{x:(w-s)/2,y:y+s+labelled+gap,s,plane:"detector"}];
  }
  const x=(w-3*s-2*gap)/2,y=head+max(top,(H-s)/2);
  return ["position","momentum","detector"].map((plane,i)=>({x:x+i*(s+gap),y,s,plane}));
}
// The detector is magnified with the momentum plane, so that the two can be compared, but not before it has begun to expand.
const magnified=({coords},plane,{zoom,spread})=>plane==="position"?zoom:plane==="detector"&&coords==="periodic"?1:spread;
/** How many samples show along a side: an even number, also while a slide glides from one magnification to another. */
const shownOf=(frame,plane,params)=>2*Math.round(frame.n/(2*magnified(frame,plane,params)));
function bounds(frame,plane,params){
  const step=plane==="position"?frame.dx:plane==="momentum"?frame.dk:frame.spacing;
  return {half:shownOf(frame,plane,params)*step/2,step};
}
function xy(p,b,state){
  const {half,step}=bounds(state.frame,b.plane,state.params);
  // A sample is drawn as a square whose corner, not its middle, is at its place on the axis.
  return [(2*(p.x-b.x)/b.s-1)*half-step/2,(1-2*(p.y-b.y)/b.s)*half-step/2];
}
const hit=(p,state)=>layout(state).find(b=>b.plane!=="detector"&&p.x>=b.x&&p.x<=b.x+b.s&&p.y>=b.y&&p.y<=b.y+b.s);
const paint=(view,state,b,from,to)=>view.act("paint",b.plane,state.params.tool,from,to,bounds(state.frame,b.plane,state.params).half*state.params.brush,PI*state.params.phase);
const timeBar=({w,head=0})=>({left:Math.max(18,w*.15),right:Math.min(w-18,w*.85),y:head+32});
const seekHere=(p,state,view)=>{const r=timeBar(state);view.seek(state.frame.end*box((p.x-r.left)/(r.right-r.left),0,1));};
const hand={
  down(p,state,view){
    const r=timeBar(state);
    if(p.x>=r.left-10&&p.x<=r.right+10&&Math.abs(p.y-r.y)<14){
      view.pause();view.hold(true);state.keep.draft={plane:"time"};seekHere(p,state,view);return true;
    }
    const b=hit(p,state);if(!b)return false;
    view.hold(true);view.act("mark");
    const at=xy(p,b,state);state.keep.draft={plane:b.plane,last:at};paint(view,state,b,at,at);return true;
  },
  move(p,state,view){
    const d=state.keep.draft;if(!d)return false;
    if(d.plane==="time"){seekHere(p,state,view);return true;}
    const b=layout(state).find(v=>v.plane===d.plane);
    const clamped={x:box(p.x,b.x,b.x+b.s),y:box(p.y,b.y,b.y+b.s)};
    const at=xy(clamped,b,state);paint(view,state,b,d.last,at);d.last=at;return true;
  },
  up(p,{keep},view){if(!keep.draft)return false;keep.draft=null;view.hold(false);return true;},
  cancel(p,{keep},view){keep.draft=null;view.hold(false);return true;},
  keys: { " ": "Put the brush down, or lift it" },
  // Without a pointer: 1 and 2 bring a brush to one of the planes, the arrows move it, the space bar puts it down and lifts it again,
  // and Escape takes it away. The arrows are for the time while there is none.
  key(key,state,view){
    const {keep}=state, brush=keep.brush;
    if(key==="1"||key==="2"){
      const plane=key==="1"?"position":"momentum";
      if(brush?.plane!==plane){keep.brush={plane,at:[0,0],down:false};view.hold(false);}
      return true;
    }
    if(!brush){
      if(key!=="ArrowLeft"&&key!=="ArrowRight")return false;
      view.step(key==="ArrowLeft"?-1:1);return true;
    }
    const b=layout(state).find(v=>v.plane===brush.plane);
    if(key==="Escape"){keep.brush=null;view.hold(false);return true;}
    if(key===" "||key==="Enter"){
      brush.down=!brush.down;view.hold(brush.down);
      if(brush.down){view.act("mark");paint(view,state,b,brush.at,brush.at);}
      return true;
    }
    const way={ArrowLeft:[-1,0],ArrowRight:[1,0],ArrowUp:[0,1],ArrowDown:[0,-1]}[key];
    if(!way)return false;
    const {half}=bounds(state.frame,brush.plane,state.params), to=brush.at.map((v,i)=>box(v+way[i]*half/20,-half,half));
    if(brush.down)paint(view,state,b,brush.at,to);
    brush.at=to;return true;
  },
  lift(key,{keep},view){if(key!==null||!keep.brush)return false;keep.brush=null;view.hold(false);return true;}, // the picture is no longer in focus
};
// Schrödinger's portrait is a photograph, and in dark ink on light paper it would be the negative of one. All three maps go with it, because
// the flight brings the portrait to the detector.
const inks=({theme,params})=>params.scene==="portrait"?photo(theme):theme;
const reads=(v)=>v>=100?v.toFixed(0):v.toPrecision(3); // and never 1.26e+3
function renderPlane(c,b,wave,state){
  const {frame,params,theme,keep}=state, n=frame.n, d=density(wave), map=inks(state);
  const side=shownOf(frame,b.plane,params), first=(n-side)/2; // the samples that show
  // Auto-exposed independently: honest probability maps, not a shared intensity unit.
  const A=peak(d)||1;
  keep.images??={}; keep.images[b.plane]??={};
  pixels(c,{width:side,height:side,at:[b.x,b.y,b.s,b.s],keep:keep.images[b.plane],fill:out=>{
    for(let row=0,p=0;row<side;row++)for(let i=0;i<side;i++,p+=4){
      const q=(first+i)*n+first+side-1-row, v=box((d[q]/A)**params.contrast,0,1);
      if(params.shade==="phase"){
        // The hues of every other demo, over the paper of the map.
        const a=3*((Math.round(atan2(wave.im[q],wave.re[q])*HUES/(2*PI))+HUES)%HUES), light=v*v;
        for(let m=0;m<3;m++)out[p+m]=level(map.ground[m]*(1-light)+hues[a+m]*light);
      }else{
        for(let m=0;m<3;m++)out[p+m]=Math.round(map.tone(m,v));
      }
      out[p+3]=255;
    }
  }});
  c.strokeStyle=theme.rule;c.lineWidth=1;c.strokeRect(b.x,b.y,b.s,b.s);
  const small=b.s<135, tiny=b.s<90;
  c.fillStyle=theme.ink;c.font=`600 ${small?11:13}px ${SANS}`;c.textAlign="left";
  c.fillText((tiny?["ψ","φ","flight"]:small?["PREPARE ψ","MOMENTUM φ","FREE FLIGHT"]:["01 · PREPARE ψ","02 · MOMENTUM φ","03 · FREE FLIGHT"])[["position","momentum","detector"].indexOf(b.plane)],b.x,b.y-7);
  const {half}=bounds(frame,b.plane,params);
  const axis=b.plane==="momentum"?"k": "x";
  c.fillStyle=theme.soft;c.font=`11px ${SANS}`;
  if(!tiny){c.textAlign="left";c.fillText(`−${reads(half)}`,b.x,b.y+b.s+15);
  c.textAlign="center";c.fillText(axis,b.x+b.s/2,b.y+b.s+15);
  c.textAlign="right";c.fillText(`+${reads(half)}`,b.x+b.s,b.y+b.s+15);}
  c.textAlign="left";
}
function draw(c,state){
  const {frame,theme}=state,waves={position:frame.initial,momentum:frame.phi,detector:frame.drawn};
  for(const b of layout(state))renderPlane(c,b,waves[b.plane],state);
  if(!state.still&&state.keep.brush){
    const {plane,at,down}=state.keep.brush, b=layout(state).find(v=>v.plane===plane), {half}=bounds(frame,plane,state.params);
    const [x,y]=[b.x+b.s*(1+at[0]/half)/2,b.y+b.s*(1-at[1]/half)/2];
    c.beginPath();c.arc(x,y,max(4,b.s*state.params.brush/2),0,2*PI);
    c.strokeStyle=inks(state).strong;c.lineWidth=down?3:1.5;c.stroke();
  }
  if(!state.still){
    const r=timeBar(state), x=r.left+(r.right-r.left)*frame.t/frame.end;
    polyline(c,[[r.left,r.y],[r.right,r.y]],theme.line,3);
    polyline(c,[[r.left,r.y],[x,r.y]],theme.soft,3);
    disc(c,x,r.y,5,theme.strong);
    c.fillStyle=theme.ink;c.font=`12px ${SANS}`;c.textAlign="left";
    c.fillText("START",r.left,r.y-8);c.textAlign="right";c.fillText("FAR FIELD",r.right,r.y-8);
    c.textAlign="center";c.fillText(`t = ${frame.t.toFixed(1)}${frame.score===null?" · near field":` · ${percent(frame.score)} match`}`,(r.left+r.right)/2,r.y-8);
  }
  // Mark matching scale relation without presenting a crossfade as evolution.
  c.fillStyle=theme.soft;c.font=`12px ${SANS}`;
  c.textAlign="center";
  const b=layout(state).find(v=>v.plane==="detector");
  if(b.s>=90)c.fillText(frame.coords==="scaled"?"x/t = k · expanded detector":"fixed position grid · near field",b.x+b.s/2,b.y+b.s+29);
}
export default define({
  name:"fourier-flight", title:"Fourier flight",tab:"Fourier flight",kind:"games",shape:"full",
  line:"Paint a wave in position or in momentum, let it fly, and see its momentum appear.",
  thumb:{from:0,to:100,seconds:6,width:700,hold:.6},still:100,
  params:{
    scene:choice("Start from",scenes,"portrait"),
    tool:choice("Brush",fields,"amp",{look:true}),
    brush:range("Brush size",[.02,.22,.01],.06,{look:true,text:v=>`${Math.round(v*100)}%`}),
    phase:range("Phase to paint",[-1,1,.05],.5,{look:true,when:p=>p.tool==="phase",text:v=>`${v.toFixed(2).replace("-","−")} π`}),
    shade:choice("Show",[["density","How likely"],["phase","How likely, and the phase as colour"]],"density",{look:true}),
    zoom:choice("Zoom of the first picture",[[1,"1×"],[2,"2×"],[4,"4×"]],4,{look:true,advanced:true,note:"At 4× you see and paint the middle quarter of its width."}),
    spread:choice("Zoom of the other two",[[1,"1×"],[2,"2×"],[4,"4×"]],1,{look:true,advanced:true,note:"The momentum and the detector zoom together, so that you can compare them."}),
    contrast:range("Contrast",[.3,1,.05],.8,{look:true,advanced:true,text:v=>v.toFixed(2),note:"Brightness is the density to this power. At 1 a place that is half as likely is half as bright, and lower values bring out faint parts."}),
    detail:choice("Points along each side",[[128,"128"],[256,"256"]],FLIGHT.n,{advanced:true,whole:true,note:"Twice as many hold momenta twice as large. What you painted is lost with its undo, because the wave starts again from the preset."}),
    span:range("Length of the flight",[20,400,10],FLIGHT.end,{of:"time",advanced:true,note:"The longer it flies, the better the detector matches the momentum plane."}),
  },
  units:ANY,
  clock:{unit:"mℓ²/ħ",real:{unit:"mℓ²/ħ",of:"time",per:()=>1},step:.25,pace:()=>8,rest:null},
  again:{act:"rewind",play:true}, // what was painted stays: "Reload preset" is what takes it away
  scrub:{label:"Free flight time",step:.1,text:t=>t.toFixed(1)},
  modes:"tool",
  simulate:p=>new FlightRun(p),
  readings:f=>({time:f.t,norm:f.norm,farFieldMatch:f.score,edgeMass:f.edge,highFrequencyMass:f.high}),
  buttons:[{label:"Reload preset",act:"reload",play:false},{label:"Undo",act:"undo",off:f=>!f.undo,play:false}],
  pictures:{stage:canvas(draw,{numbers:true,hand,label:"Three quantum probability maps. Draw with a finger or pointer in the first two panels; the third shows actual free flight. With keys: 1 or 2 brings a brush to a panel, arrows move it, the space bar puts it down or lifts it, and Escape takes it away."})},
  words:["Paint amplitude or phase on the preparation or momentum plane, with a pointer or with the keys 1 and 2, the arrows and the space bar. Press play, or drag the live time ruler. The middle plane doesn't change during free motion; the detector spreads until it resembles that plane.",STORY],
  tell:(f,p,say)=>({
    figure:[f.score===null?"Near field":percent(f.score),f.score===null?"flight still on the fixed grid":"far-field density agreement"],
    story:f.score===null?"Near field: the wave still carries its initial position structure.": "The detector expands with time. Its physical position divided by flight time approaches the initial momentum ($m = \\hbar = 1$).",
    rows:[["Flight time",say(f.t,"time",2)],["Integrated probability",f.norm.toFixed(6)],["Edge mass · preparation",percent(f.edge)],["High-frequency band mass",percent(f.high)],["Sampling",f.edge>.02||f.high>.02?"Caution: edge/Nyquist content":"Low edge-band content (diagnostic)"]],
  }),
  leavesOut:"One particle without spin, slow against light, that nothing touches on its way. What you paint past the edge of the grid, or finer than its points, is lost, and the panel warns when that counts.",
  notes:[
    ["Free flight, not circuit QFT","The free operator acts by $\\exp(-i\\hbar|k|^2t/(2m))$ on the spatial Fourier transform. At late time $|\\psi(x,t)|^2 \\approx (m/(\\hbar t))^2 |\\varphi(mx/(\\hbar t))|^2$ in two dimensions. Both far-field densities are compared with the $d^2k$ measure; agreement is 1 minus their total variation distance."],
    ["A portrait hidden in a wave","The 1933 photograph is the chosen momentum probability density. Its square-root amplitude with constant spectral phase is inverse transformed and normalized. The resulting localized central feature has structured complex tails; it is not an ordinary Gaussian. Free evolution reveals the encoded image, not an image-overlay animation."],
    ["Two sampled representations","Before the detector's spacing reaches the source grid spacing, periodic spectral propagation has no time-discretization error. Later the sampled open-space Fresnel integral (source chirp, Fourier transform and output chirp) evaluates the expanding detector directly: no repeated steps or output wrap. Initial boundary/truncation and Nyquist content can spoil accuracy, especially after extreme brush edits; the two edge readouts are diagnostics, not error bounds."],
    ["Read the images","Zoom, contrast and exposure, which goes by the brightest place of each picture, only change what you see. Phase colour preserves brightness dependence on density, and on the expanded detector it leaves out the factor $\\exp(imx^2/(2\\hbar t))$, which turns too fast to draw. Units: $m = \\hbar = 1$, $p = \\hbar k$; each axis gives physical extent, not an identical spatial scale. Portrait: unknown photographer, Polish National Digital Archive 1-E-939, 1933, public domain; see docs/fourier-flight.md."],
  ],
});
