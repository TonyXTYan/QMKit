// Rice–Mele pump. Units: ħ=1, mean hopping J, cell length a=1.
// H(k,θ)=d·σ, d=(v+w cos k,w sin k,Δ sin θ+b),
// v=J+δ cos θ, w=J−δ cos θ. One occupied lower band, uniform k.
// Bloch vectors evolve exactly for each frozen midpoint Hamiltonian.
// Transport is the integrated expectation of ∂H/∂k, not a cartoon. In JavaScript only, beside the library and not a part of it.
const TAU = 2*Math.PI;
const dot = (a,b) => a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const norm = a=>Math.hypot(...a);
const cross = (a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const scale = (a,s)=>a.map(x=>x*s);
const add = (a,b)=>a.map((x,i)=>x+b[i]);
export const defaults = Object.freeze({J:1,delta:.65,Delta:1.15,bias:0,direction:1,duration:40,cycles:1,nk:80,dt:.025});
export function hamiltonian(k,theta,p=defaults){
  const v=p.J+p.delta*Math.cos(theta), w=p.J-p.delta*Math.cos(theta);
  return {d:[v+w*Math.cos(k),w*Math.sin(k),p.Delta*Math.sin(theta)+p.bias],velocity:[-w*Math.sin(k),w*Math.cos(k),0]};
}
function rotate(s,d,t){
  const m=norm(d); if(m===0) return s.slice();
  const a=scale(d,1/m), c=Math.cos(2*m*t), q=Math.sin(2*m*t);
  return add(add(scale(s,c),scale(cross(a,s),q)),scale(a,dot(a,s)*(1-c)));
}
export function validate(opts={}){
  const p={...defaults,...opts};
  for(const key of Object.keys(defaults)) if(!Number.isFinite(p[key])) throw new RangeError(key+' must be finite');
  if(!(p.J>0&&p.delta>0&&p.delta<=p.J&&p.Delta>0&&Math.abs(p.bias)<=10&&[1,-1].includes(p.direction)&&p.duration>0&&Number.isInteger(p.cycles)&&p.cycles>=1&&p.cycles<=10&&Number.isInteger(p.nk)&&p.nk>=8&&p.nk<=512&&p.dt>0))throw new RangeError('invalid pump parameters');
  return p;
}
// The gap minimum is evaluated exactly: k=π minimizes |d|, then optimize a quadratic in sin θ.
export function minimumGap(opts={}){
  const p=validate(opts), A=p.Delta*p.Delta-4*p.delta*p.delta;
  const xs=[-1,1];
  if(A>0) xs.push(Math.max(-1,Math.min(1,-p.Delta*p.bias/A)));
  return 2*Math.sqrt(Math.max(0,Math.min(...xs.map(x=>4*p.delta*p.delta*(1-x*x)+(p.Delta*x+p.bias)**2))));
}
export function idealIndex(opts={}){
  const p=validate(opts);
  if(Math.abs(Math.abs(p.bias)-p.Delta)<1e-10)return null; // gap closes
  return Math.abs(p.bias)<p.Delta?p.direction:0;
}
// k uniform on full Brillouin zone. A filled band has one particle per cell.
// Rotating each pure two-level density matrix is equivalent to unitary evolution.
export class Pump {
  constructor(opts={}){
    this.p=validate(opts); this.ks=Array.from({length:this.p.nk},(_,i)=>-Math.PI+TAU*i/this.p.nk);
    this.spins=this.ks.map(k=>{const {d}=hamiltonian(k,0,this.p);return scale(d,-1/norm(d));});
    this.t=0;this.q=0;this.end=this.p.duration*this.p.cycles;this.history=[this.frame()];
  }
  theta(t=this.t){return this.p.direction*TAU*t/this.p.duration;}
  step(h){
    if(!Number.isFinite(h)||h<0)throw new RangeError('step must be finite and nonnegative');
    h=Math.min(h,this.end-this.t);if(h<=0)return;
    const th=this.theta(this.t+h/2);let current=0;
    for(let j=0;j<this.ks.length;j++){
      const {d,velocity}=hamiltonian(this.ks[j],th,this.p);
      const s=rotate(this.spins[j],d,h/2);
      current+=dot(s,velocity);this.spins[j]=rotate(s,d,h/2);
    }
    this.q+=h*current/this.ks.length;this.t+=h;
  }
  advance(amount){
    if(!Number.isFinite(amount)||amount<0)throw new RangeError('advance must be finite and nonnegative');
    const target=Math.min(this.end,this.t+amount);
    while(target-this.t>1e-10)this.step(Math.min(this.p.dt,target-this.t));
    if(target>this.t)this.step(target-this.t);
    const f=this.frame();this.history.push(f);return f;
  }
  frame(){
    const th=this.theta();let excitation=0,subA=0,velocity=0,maxNormError=0;
    for(let j=0;j<this.ks.length;j++){
      const {d,velocity:v}=hamiltonian(this.ks[j],th,this.p),s=this.spins[j],m=norm(d);
      excitation+= m>1e-12? (1+dot(s,d)/m)/2:0.5;
      subA+=(1+s[2])/2; velocity+=dot(s,v);maxNormError=Math.max(maxNormError,Math.abs(norm(s)-1));
    }
    return {t:this.t,theta:th,q:this.q,excitation:excitation/this.ks.length,subA:subA/this.ks.length,current:velocity/this.ks.length,normError:maxNormError};
  }
}
export function simulate(opts={}){
  const pump=new Pump(opts);pump.advance(pump.end);return pump.frame();
}
// Gauge-invariant lattice plaquette phase from overlaps of analytic lower-band spinors.
// This is a separate stationary-band computation, not the dynamical current integral.
// Orientation links k then θ. In this sign convention the result is the adiabatic Q.
function lower(d){
  const [x,y,z]=scale(d,1/norm(d));
  if(z>=0){const a=Math.sqrt((1+z)/2);return [[-x/(2*a),y/(2*a)],[a,0]];}
  const a=Math.sqrt((1-z)/2);return [[a,0],[-x/(2*a),-y/(2*a)]];
}
function overlap(a,b){let re=0,im=0;for(let i=0;i<2;i++){re+=a[i][0]*b[i][0]+a[i][1]*b[i][1];im+=a[i][0]*b[i][1]-a[i][1]*b[i][0];}return Math.atan2(im,re);}
export function berryIndex(opts={},mesh=48){
  const p=validate(opts);if(!Number.isInteger(mesh)||mesh<8||mesh>256)throw new RangeError('mesh 8–256 required');
  if(minimumGap(p)<1e-10)return null;
  const u=Array.from({length:mesh},(_,j)=>Array.from({length:mesh},(_,l)=>lower(hamiltonian(-Math.PI+TAU*j/mesh,p.direction*TAU*l/mesh,p).d)));
  let sum=0;
  for(let j=0;j<mesh;j++)for(let l=0;l<mesh;l++){
    const a=u[j][l],b=u[(j+1)%mesh][l],c=u[(j+1)%mesh][(l+1)%mesh],d=u[j][(l+1)%mesh];
    const ph=overlap(a,b)+overlap(b,c)+overlap(c,d)+overlap(d,a);
    sum+=Math.atan2(Math.sin(ph),Math.cos(ph));
  }
  return sum/TAU;
}
