"""Independent nonlinear planar-collapse reference for the actual JS particle mesh.

Run from anywhere: python3 tests/symbolic/optional/clumping-sheet-reference.py
Requires NumPy and Node. The production 2D simulation is restricted to a planar
perturbation, with identical initial data and a pure matter universe. The independent
1D periodic sheet force is found by ranking positions, without a mesh or FFT.
"""
import json
from pathlib import Path
import subprocess

import numpy as np

ROOT = Path(__file__).resolve().parents[3]
A0, AMPLITUDE = 0.1, 0.2


def initial(n):
    q = (np.arange(n) + 0.5) / n
    displacement = -AMPLITUDE * np.sin(2 * np.pi * q) / (2 * np.pi)
    return q + displacement, np.sqrt(A0) * displacement


def reference(n, end, max_step):
    # In EdS H/H0=a^(-3/2); u=ln a, dp/du=√a F and dx/du=p/√a.
    # F' = -3/2 δ(x), with delta the density contrast of n equal sheets.
    # The average of left and right forces at the sheet excludes self force.
    # The periodic integration constant is set by zero mean force.
    x, p = initial(n)
    start, stop = np.log(A0), np.log(end)
    steps = int(np.ceil((stop - start) / max_step))
    h = (stop - start) / steps

    def rhs(u, x, p):
        wrapped = x % 1
        ranks = np.argsort(np.argsort(wrapped))
        f = 1.5 * (wrapped - (ranks + 0.5) / n)
        f -= f.mean()
        return p * np.exp(-u / 2), f * np.exp(u / 2)

    # Explicit midpoint, independent of the lab's kick-drift-kick schedule.
    for i in range(steps):
        u = start + i * h
        dx, dp = rhs(u, x, p)
        dx2, dp2 = rhs(u + h / 2, x + h / 2 * dx, p + h / 2 * dp)
        x, p = x + h * dx2, p + h * dp2
    return x % 1, p


def production(n, end, step):
    code = """import { Clumping, Growing } from './demos/parts/clumping.js';
const [n,end,step,a0,amp]=JSON.parse(process.argv[1]);
const cloud=new Clumping(()=>.37,{n}).with.clouds[0].cloud;
for(let j=0;j<n;j++)for(let i=0;i<n;i++){
  const id=j*n+i,q=(i+.5)/n,dis=-amp*Math.sin(2*Math.PI*q)/(2*Math.PI);
  cloud.x[id]=q+dis; cloud.y[id]=(j+.5)/n;
  cloud.u[id]=Math.sqrt(a0)*dis; cloud.v[id]=0;
}
const g=new Growing({dark:1,gas:0,light:0,empty:0},[{cloud,share:1,free:()=>true}],a0,n);
const count=Math.ceil(Math.log(end/a0)/step),du=Math.log(end/a0)/count;
for(let i=0;i<count;i++)g.step(du);
let transverse=0;
for(let j=0;j<n;j++)for(let i=0;i<n;i++){
  const id=j*n+i;
  transverse=Math.max(transverse,Math.abs(cloud.y[id]-(j+.5)/n),Math.abs(cloud.v[id]));
}
console.log(JSON.stringify({x:Array.from(cloud.x.slice(0,n)),p:Array.from(cloud.u.slice(0,n)),a:g.a,transverse}));
"""
    stdout = subprocess.check_output(["node", "--input-type=module", "-e", code,
                                      json.dumps([n, end, step, A0, AMPLITUDE])],
                                     cwd=ROOT, text=True)
    data = json.loads(stdout)
    assert abs(data["a"] - end) < 1e-10 and data["transverse"] < 1e-10, data["transverse"]
    return np.array(data["x"]), np.array(data["p"])


def wiggles(x, harmonics=4):
    # Fourier coefficients directly from particles, not from either force mesh.
    return np.exp(-2j * np.pi * np.outer(np.arange(1, harmonics + 1), x)).mean(axis=1)


def errors(actual, expected):
    x, p = actual
    ref_x, ref_p = expected
    dx = (x - ref_x + 0.5) % 1 - 0.5
    return np.sqrt(np.mean(dx**2)), np.sqrt(np.mean((p - ref_p)**2)), np.max(np.abs(wiggles(x) - wiggles(ref_x)))


if __name__ == "__main__":
    previous = {}
    for n in (32, 64, 128):
        for end in (.4, .8):
            ref = reference(n, end, .0005)
            finer = reference(n, end, .00025)
            converged = errors(ref, finer)
            assert max(converged) < .001, (n, end, converged)
            coarse = production(n, end, .04)
            fine = production(n, end, .02)
            actual = errors(fine, finer)
            change = errors(coarse, fine)
            print(f"n={n:3}, a={end}: rms position, rms momentum, absolute Fourier error")
            print("  reference refinement", converged)
            print("  JS time refinement  ", change)
            print("  JS vs reference     ", actual)
            # The force mesh filters small scales; tighten acceptance as n
            # increases, and require a visible convergence trend in trajectories.
            assert max(change) < .0003, (n, end, change)
            if end in previous:
                assert actual[0] < previous[end][0]
                assert actual[1] < previous[end][1]
            previous[end] = actual
            if n == 128:
                assert actual[0] < .0005 and actual[1] < .0007 and actual[2] < .0007, (n, end, actual)
            # Before shell crossing the exact planar growing solution is x =
            # q + (a/a0) ψ0(q); this is another independent check.
            if end < A0 / AMPLITUDE:
                q = (np.arange(n) + .5) / n
                x0, _ = initial(n)
                d = (end/A0)*(x0 - q)
                assert max(errors(finer, (q+d, np.sqrt(end)*d))) < 1e-6
            else:
                # First crossing occurred at a=.5. Demonstrate multistreaming,
                # rather than treating a linear density ripple as a collapsed clump.
                assert np.any(np.diff(finer[0]) < 0)
                assert np.any(np.diff(fine[0]) < 0)
