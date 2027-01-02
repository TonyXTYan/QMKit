"""Independent flattened-disc vs production spherical Yukawa proxy.
Run: python3 tests/symbolic/optional/disc-shell-reference.py
Requires NumPy, SciPy and Node. G=M=radial scale=1 in these controlled
profiles. This compares numerical samples, not a uniform geometry/radius
error bound. The scalar-screening and SIDM approximations are distinct
problems and not validated by a Yukawa comparison.
"""
import json
from pathlib import Path
import subprocess

import numpy as np
from scipy.special import ive, kve, j1, roots_legendre
from scipy.integrate import quad

ROOT = Path(__file__).resolve().parents[3]
RADII = np.geomspace(.2, 12, 33)
RANGES = (1., 3., 10., 30.)

# Normalised surface density Hankel transforms (with 2π folded in):
# exp(-R)/(2π), Kuzmin 1/[2π(1+R²)^1.5], Gaussian exp(-R²/2)/(2π).
PROFILES = {
    "thin exponential": (lambda k: (1+k*k)**-1.5, 0., 500.),
    "thin Kuzmin": (lambda k: np.exp(-k), 0., 36.),
    "thick Gaussian": (lambda k: np.exp(-k*k/2), .25, 12.),
}


def quadrature(radii, profile, mu, refinement=1):
    """Fourier-Bessel Green function of (∇²-μ²)φ=4πGρ.
    For a separable radial profile with exponential height h, vertical
    integration multiplies the midplane potential kernel by 1/(1+hκ).
    v²=R dφ/dR, κ=sqrt(k²+μ²).
    """
    transform, height, end = profile
    radii = np.asarray(radii)
    # Composite Gauss-Legendre, short panels relative to the fastest
    # Bessel oscillations; refine both integration range and panel width.
    count = int(np.ceil(end * refinement * max(1., radii.max()) * 2 / np.pi * refinement))
    edges = np.linspace(0, end * refinement, count+1)
    x, w = roots_legendre(12)
    k = ((edges[1:] + edges[:-1])[:, None]/2 + np.diff(edges)[:, None]*x/2).ravel()
    weights = (np.diff(edges)[:, None]*w/2).ravel()
    kap = np.sqrt(k*k+mu*mu)
    kernel = weights * (k*k/kap) * transform(k)/(1+height*kap)
    return np.concatenate([q * (j1(np.outer(q,k)) @ kernel)
                           for q in np.array_split(radii,max(1,int(np.ceil(len(radii)/12))))])


def production(ranges, radii, profile, edge, grid=None, values=None):
    code = """import fs from 'node:fs';
import {faded,G} from './demos/parts/galaxy.js';
const {ranges,radii,profile,edge,grid,values}=JSON.parse(fs.readFileSync(0,'utf8'));
let rRequested=[];
const mass=r=>{rRequested.push(r);return 0};
if(!grid){for(let l of ranges)for(let r of radii)faded(mass,r,l,edge);
console.log(JSON.stringify(rRequested));}
else {
  let i=0;
  const use=r=>{if(Math.abs(r-grid[i])>1e-12*Math.max(1,r))throw Error('shell radius mismatch');return values[i++]/G;};
  const out=ranges.map(l=>radii.map(r=>faded(use,r,l,edge)));
  if(i!==values.length)throw Error('shell count mismatch');
  console.log(JSON.stringify(out));
}"""
    result = subprocess.run(["node","--input-type=module","-e",code],cwd=ROOT,
                            input=json.dumps(dict(ranges=ranges,radii=radii.tolist(),profile=profile,edge=edge,
                                                  grid=grid,values=values)),text=True,capture_output=True,check=True)
    return json.loads(result.stdout)


def mass_values(name, radii, profile):
    r=np.asarray(radii)
    if name=="thin exponential":
        y=r/2
        # Freeman's Newtonian result; scaled Bessel products avoid overflow.
        v2=2*y*y*(ive(0,y)*kve(0,y)-ive(1,y)*kve(1,y))
    elif name=="thin Kuzmin":
        v2=r*r/(1+r*r)**1.5
    else:
        # Exact Newtonian Hankel integral evaluated on a dense logarithmic
        # table, then interpolated at the actual shell nodes requested by JS.
        q=np.geomspace(r.min(),r.max(),3200)
        vtab=quadrature(q,profile,0.)
        qfine=np.geomspace(r.min(),r.max(),6400)
        vf=quadrature(qfine,profile,0.,refinement=2)
        v2=np.interp(np.log(r),np.log(qfine),vf)
        coarse=np.interp(np.log(r),np.log(q),vtab)
        assert np.max(np.abs(v2-coarse)) < 1e-5
    return r*v2



def selectable_presets():
    """Audit the present UI control domain (a representative sample)."""
    code = """import { G,faded,shining,haloOf,speeds,USUAL } from './demos/parts/galaxy.js';
import { curves } from './demos/parts/galaxy-run.js';
import { GALAXIES } from './demos/parts/galaxy-data.js';
const negative=[];let tested=0, configurations=0;
for(const [galaxy,data] of Object.entries(GALAXIES))
for(const range of [10,20,50,100,640,5000])
for(const stars of [.1,.5,1])
for(const halo of [null,1e8,1e11,1e13]){
 const p={...USUAL,galaxy,range,stars,bulge:stars*USUAL.bulge/USUAL.stars,
          dark:halo===null?'none':'triplet',gravity:'massive',halo};
 const ls=shining(galaxy,p),dark=haloOf(p,halo,r=>Math.max(r*ls(r)/G,0));
 const m=r=>r*ls(r)/G+(dark?dark.mass(r):0);
 const radii=Array.from({length:121},(_,k)=>data.rows.at(-1)[0]*Math.max(k,.05)/120);
 const edge=Math.max(dark?.edge??0,data.rows.at(-1)[0]),bad=[];
 const curve=curves(p);
 configurations++;
 if(curve.theory.length!==radii.length || curve.radii.length!==radii.length ||
    curve.v2.length!==radii.length)throw Error('theory sample count disagrees');
 for(const [k,r] of radii.entries()){
   tested++;
   const v2=faded(m,r,range,edge);
   if(!Number.isFinite(v2))throw Error('nonfinite squared speed in sampled preset');
   if(v2<0)bad.push([r,v2]);
   if(curve.radii[k]!==r || curve.v2[k]!==v2 ||
      (v2<0 ? curve.theory[k]!==null : curve.theory[k]!==Math.sqrt(v2)))
     throw Error('theory sample disagrees with independently evaluated signed squared speed');
 }
 const curveGaps=curve.theory.filter(v=>v===null).length;
 if(curveGaps!==curve.invalidRadii)throw Error('theory gap count disagrees with invalid radii');
 if(curveGaps!==bad.length)throw Error('theory gap count disagrees with negative squared speeds');
 if(bad.length){
   negative.push({galaxy,range,stars,halo,negative:bad.length,
     example:bad[0],min:Math.min(...bad.map(x=>x[1])),
     compatibilitySpeed:speeds(p,[bad[0][0]],halo)[0],
     curveGaps});
 }
}
// The zero-gravity mode supplies genuine zeros not encountered in the sweep.
const zero=curves({...USUAL,gravity:'none',dark:'none'});
if(zero.theory.length!==121 || zero.v2.length!==121 || zero.invalidRadii!==0 ||
   zero.v2.some(v=>v!==0) || zero.theory.some(v=>v!==0))
  throw Error('genuine zero squared speeds must remain valid plotted zeros');
console.log(JSON.stringify({tested,configurations,zeroSamples:zero.theory.length,negative}));"""
    out=subprocess.check_output(["node","--input-type=module","-e",code],cwd=ROOT,text=True)
    results=json.loads(out)
    assert results["tested"]==43560
    assert results["configurations"]==360
    assert results["zeroSamples"]==121
    print("Sampled UI/API domain:",json.dumps(results))
    # Report negative-speed examples without defining them to be desirable;
    # a later model or presentation change can legitimately alter the list.
    return results


if __name__=="__main__":
    for name, profile in PROFILES.items():
        newton=quadrature(RADII,profile,0.)
        newton_fine=quadrature(RADII,profile,0.,2)
        assert np.max(np.abs(newton-newton_fine))<1e-5
        peak=np.sqrt(newton_fine.max()) # peak across this sampled radius set
        if name!="thick Gaussian":
            assert np.max(np.abs(mass_values(name,RADII,profile)/RADII-newton_fine))<1e-5
        exact=np.array([quadrature(RADII,profile,1/l) for l in RANGES])
        fine=np.array([quadrature(RADII,profile,1/l,2) for l in RANGES])
        assert np.max(np.abs(exact-fine))<1e-5
        assert np.all(fine>0)
        print(name,"quad v² refinement",float(np.max(np.abs(exact-fine))),"sampled Newton peak",peak)
        # Physical mass enclosed by a sphere, unlike the effective mass
        # inferred from the midplane Newtonian orbital speed.
        if name=="thin exponential":
            enclosed=1-(1+RADII)*np.exp(-RADII)
        elif name=="thin Kuzmin":
            enclosed=1-1/np.sqrt(1+RADII**2)
        else:
            height=profile[1]
            enclosed=np.array([quad(lambda r:r*np.exp(-r*r/2)*(-np.expm1(-np.sqrt(max(0,R*R-r*r))/height)),0,R,
                                      epsabs=1e-10)[0] for R in RADII])
        proxy=RADII*newton_fine
        print("  effective/physical spherical enclosed mass:",float(np.min(proxy/enclosed)),float(np.max(proxy/enclosed)))
        # Match the exact shell integration endpoint and nodes used by the
        # production function. Check sensitivity to the chosen outer cut-off.
        found=[]
        for edge in (60.,120.):
            grid=production(RANGES,RADII,name,edge)
            values=mass_values(name,grid,profile).tolist()
            got=np.asarray(production(RANGES,RADII,name,edge,grid,values))
            found.append(got)
        actual=found[1]
        for i,l in enumerate(RANGES):
            diff=np.max(np.abs(np.sqrt(np.maximum(actual[i],0))-np.sqrt(fine[i])))/peak
            trunc=np.max(np.abs(np.sqrt(np.maximum(actual[i],0))-np.sqrt(np.maximum(found[0][i],0))))/peak
            bad=np.count_nonzero(actual[i]<=0)
            print(f"  lambda={l:2g} max sampled peak-normalised speed error={diff:.6f}; edge/grid sensitivity={trunc:.6f}; nonpositive v²={bad}")
            assert trunc < .0001
            # These are test thresholds for this finite set of inputs only.
            thresholds={"thin exponential": (.12,.04,.006,.001),
                        "thin Kuzmin": (.10,.04,.008,.002),
                        "thick Gaussian": (.06,.015,.002,.001)}
            assert diff<thresholds[name][i]
            if l>=3:
                assert bad==0
            elif name!="thin Kuzmin":
                # Record the known failure mode rather than concealing it
                # behind the clipped speed used by this numerical comparison.
                assert bad>0 and np.all(fine[i][actual[i]<=0]>0)

    selectable_presets()
