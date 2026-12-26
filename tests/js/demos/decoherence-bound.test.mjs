// An independent exact-arithmetic formula for the splitting error, evaluated
// numerically against the actual mean maps used by Single. No sampling of
// starting points is needed for the maximum over the Bloch ball.
import { test } from "node:test";
import assert from "node:assert/strict";
import { imageOf, moved, LUCK } from "../../../demos/parts/qubit-noise.js";

const { exp, expm1, cos, sin, cosh, sinh, sqrt, hypot, PI } = Math;
const mul = (a,b) => [a[0]*b[0]+a[1]*b[2], a[0]*b[1]+a[1]*b[3], a[2]*b[0]+a[3]*b[2], a[2]*b[1]+a[3]*b[3]];
const rotation = w => [cos(w),-sin(w),sin(w),cos(w)];
const I = [1,0,0,1];
const power = (m,n) => { let out=I; while(n>0) { if(n%2) out=mul(out,m); m=mul(m,m); n=Math.floor(n/2); } return out; };
const times = (m,k) => m.map(x=>x*k);
const geom = (k,t) => k===0?t:-expm1(-k*t)/k;

function steps({ damp:a, depolarise:p, dephase:d, axis, turning, warm },h) {
  const w=-2*PI*turning;
  const dx=axis==="x"?0:d, dy=axis==="y"?0:d, dz=axis==="z"?0:d;
  const k=p+a/2+(dx+dy)/2, q=(dy-dx)/2;
  const s2=q*q-w*w, s=sqrt(Math.abs(s2));
  const C=s2>=0?cosh(s*h):cos(s*h);
  const D=s===0?h:(s2>=0?sinh(s*h):sin(s*h))/s;
  const exact=times([C+q*D,-w*D,w*D,C-q*D],exp(-k*h));
  const R=rotation(w*h/2);
  const split=times(mul(mul(R,[exp(-dx*h),0,0,exp(-dy*h)]),R),exp(-(p+a/2)*h));
  const kz=a+p+dz, c=a*(1-2*warm);
  const bzExact=c*geom(kz,h);
  const bzSplit=(1-2*warm)*(-expm1(-a*h/2))*(1+exp(-(a/2+p+dz)*h));
  return { exact, split, deltaZ:bzSplit-bzExact, kz };
}

function worst(noise,h,n,fraction=0) {
  const full=steps(noise,h), partial=steps(noise,h*fraction);
  const E=mul(partial.exact,power(full.exact,n));
  const S=mul(partial.split,power(full.split,n));
  const [a,b,c,d]=S.map((x,i)=>x-E[i]);
  // Largest singular value squared of a 2x2 matrix.
  const u=a*a+c*c, v=b*b+d*d, uv=a*b+c*d;
  const norm2=(u+v+hypot(u-v,2*uv))/2;
  const z=exp(-full.kz*h*fraction)*full.deltaZ*
    (full.kz===0?n:expm1(-full.kz*h*n)/expm1(-full.kz*h))+partial.deltaZ;
  return sqrt(norm2+z*z);
}

test("closed block formulas agree with actual mean-map composition and bound every starting state",()=>{
  for (const axis of ["x","y","z"]) for (const damp of [0,.7,2]) for (const turning of [0,.37,2]) {
    const noise={damp,turning,axis,dephase:1.35,depolarise:.26,warm:.14};
    const h=12/LUCK.steps,n=11,f=.37;
    const partialTime=h*f;
    const one=(dt)=>{
      const leak=imageOf({damp,warm:noise.warm},dt/2), turn=imageOf({turning},dt/2);
      const blur=imageOf({dephase:noise.dephase,axis,depolarise:noise.depolarise},dt);
      return r=>[leak,turn,blur,turn,leak].reduce((v,m)=>moved(m,v),r);
    };
    const full=one(h), partial=one(partialTime);
    const actual=r=>{ let v=r; for(let i=0;i<n;i++) v=full(v); return partial(v); };
    const truth=imageOf(noise,(n+f)*h);
    const bound=worst(noise,h,n,f);
    let largest=0;
    for(let j=0;j<720;j++){
      const r=[cos(j*PI/360),sin(j*PI/360),0];
      const a=actual(r),b=moved(truth,r);
      const error=hypot(...a.map((x,i)=>x-b[i]));
      assert.ok(error<=bound+1e-12);
      largest=Math.max(largest,error);
    }
    assert.ok(Math.abs(largest-bound)<2e-7, `${axis} ${damp} ${turning}: ${largest} versus ${bound}`);
  }
});
