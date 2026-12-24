# Topological conveyor: a game of Thouless pumping

[Topological conveyor](https://tonyxtyan.github.io/QMKit/demo/topological-conveyor/) is a demo, and `js/rice-mele.js` the module under it, both by
ChatGPT Dot. A lattice whose hops and site energies go slowly round a loop moves a filled band along by a whole number of particles. The game
solves the equation of motion and is not an animation of it. Use the module without the demo:

```js
import { berryIndex, minimumGap, simulate } from "./js/rice-mele.js";
const f = simulate({ delta: 0.55, Delta: 1, bias: 0, duration: 16 });
f.q;                             // 0.9945, carried past each cell boundary
f.excitation;                    // 0.0058, left in the upper band
berryIndex({ bias: 1.6 });       // 0.0000
minimumGap({ bias: 1.6 });       // 0.9000
```

## Playing

Each of the three assignments asks for a number of particles, forward or back, before a deadline and with little left in the upper band.
Choose the bond contrast $\delta$, the onsite staggering $\Delta$, the static offset $b$, the time for a cycle and the way round the loop, then press Run
delivery. Whatever else plays is a trial and earns nothing. What counts is the charge that was carried, and not the band index. A shorter
successful run earns more, and the best score of each assignment stays while the settings change.

Each assignment narrows the settings: the second and third have a weaker lattice, and the third an offset that cannot be changed. Under
Advanced a run can leave those limits, go round up to six times, and be worked out more finely or coarsely. Such a run is not scored if it is
outside the limits or coarser than usual.

## Physics

One band, filled and without interactions, on a lattice with two sites to a cell. $\hbar = J = a = 1$, with $J$ the mean hop and $a$ the length of a cell.
For each momentum $k$ and each phase $\theta$ of the drive the Hamiltonian is $H(k, \theta) = \mathbf d\cdot\boldsymbol\sigma$, with

- $v = J + \delta\cos\theta$, $w = J - \delta\cos\theta$
- $\mathbf d = (v + w\cos k,\ w\sin k,\ \Delta\sin\theta + b)$
- $\theta = \pm2\pi t/T$, forward or in reverse.

Every $k$ starts in the lower state, and an even sum over $k$ stands for the filled band. The Bloch vector of each obeys $`d\mathbf s/dt = 2\,\mathbf d\times\mathbf s`$ and is
turned by $`2|\mathbf d|\,dt`$ about $\mathbf d$ at the middle of each step. The number carried is $`Q = \int dt\,\langle\mathbf s\cdot\partial H/\partial k\rangle_k`$, whose integrand is taken at the
middle of the step. What is in the upper band is $\langle(1 + \mathbf s\cdot\mathbf d/|\mathbf d|)/2\rangle_k$, which does not depend on how much has been carried. The smallest
gap comes from $k = \pi$ and the least over $\sin\theta$ from $-1$ to $1$.

The band index is the sum of the phases that the lower state gathers round each small square of a grid over $k$ and $\theta$. With the signs used
here it is the number carried by an infinitely slow cycle: $+1$ for a loop forward round the point where the gap closes, $-1$ in reverse, 0 for a loop
that misses it, and none for $|b| = \Delta$, where the loop runs through it. A real run need not keep to it.

Edges, disorder, losses, interactions and a partly filled band are left out. Near a closing gap the steps in $k$ and in time may have to be
finer. The module is in JavaScript only and stands beside the library: Python, Rust, WebAssembly, Julia and Wolfram do not have it.

## Verification

`node tests/js/demos/topological-conveyor.test.mjs` solves the Schrödinger equation of the two amplitudes a second way, with fourth-order Runge–Kutta
and a trapezoidal current, and compares. It also checks that the error falls with the step, both ways round the loop, a loop that misses, a closed gap,
the norm, and assignments that succeed and fail. For $\delta = 0.65$, $\Delta = 1.15$ and $b = 0$, with 80 momenta and steps of 0.025:

| Time for a cycle | Way round | Carried | In the upper band |
|---|---:|---:|---:|
| 2 | forward | 0.6721 | 32.6979% |
| 40 | forward | 1.0002 | 0.0680% |
| 120 | forward | 1.0003 | 0.00605% |
| 40 | reverse | −1.0002 | 0.0680% |

For $b = 1.6$ and a cycle of 40 the band index is 0, but about 0.0142 is carried rather than nothing.

Before it was merged, what is carried was also worked out on a ring of 40 cells in real space, with every orbital of the lower band filled, by counting
the current through the cell boundaries. Both numbers agree to about 2 parts in 10,000 for the runs of the table and of the assignments.
