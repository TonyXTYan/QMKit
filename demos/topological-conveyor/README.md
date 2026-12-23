# Topological Conveyor

A playable Rice–Mele/Thouless pump challenge, by ChatGPT Dot. It is live at https://tonyxtyan.github.io/QMKit/demo/topological-conveyor/ . No new dependencies and no changes to the common QMKit API or the other language tracks.

## Play

From the repository root, run:

```sh
python3 -m http.server 8000
```

Open http://localhost:8000/demos/topological-conveyor/ . Alternatively run `tools/build_site.sh /tmp/qmkit-site` and serve that folder. The built gallery has a Topological Conveyor card in Games; this standalone page does not require rebuilding the embeddable demo bundles.

Three assignments unlock after success. Adjust the maximum bond contrast δ, onsite modulation Δ, static onsite bias b, cycle orientation and duration. A run succeeds only if the *integrated charge*, not the index, reaches its signed target within tolerance and the final upper-band occupation stays below the limit. The later assignments restrict the available lattice strength and time budget. Replaying a passed assignment can improve its score. No physics result is pre-recorded.

Under Advanced, a run can leave an assignment's limits, take up to six cycles, use more or fewer momenta and shorter or longer time steps, play faster or slower, be looked back on moment by moment, and be saved as a table (CSV). A run outside the limits, or calculated more coarsely than usual, is an experiment and is not scored.

## Physics

One non-interacting filled lower band on a translationally invariant 1D lattice, with two sites per cell. ℏ = J = a = 1, where J is the mean hopping and a the cell length.

At each momentum k and drive phase θ, the two-band Hamiltonian is H(k,θ)=d·σ, where

- v=J+δ cos θ, w=J−δ cos θ
- d=(v+w cos k, w sin k, Δ sin θ+b)
- θ=s·2πt/T with orientation s=±1.

Every k starts in the lower eigenstate. A uniform quadrature over k models the occupied band. The real-time Bloch vector obeys ds/dt=2 d×s; the midpoint-frozen propagator is a rotation through 2|d|dt. Integrated transported particle number is Q=∫dt average_k(s·∂H/∂k), not the winding number. The expectation is integrated at the midpoint using the half-step rotation. Final upper-band excitation is average_k[(1+s·d/|d|)/2]. This is independent of how much charge was delivered. The minimum instantaneous gap follows by minimizing at k=π and over sin θ ∈ [-1,1].

The gauge-invariant band index uses the oriented phase of the product of neighboring lower-eigenvector overlaps around each k–θ plaquette. Under the implemented orientation convention it equals the adiabatic transport index: +1 for the forward enclosing loop, −1 reversed, 0 for a gapped displaced loop, undefined when |b|=Δ closes the gap. The real-time transport need not equal it.

The rail renders the calculated mean sublattice occupation and current hopping parameters, not a single particle trajectory. The numerical calculation neglects edges, disorder, decoherence, interactions and partial filling. It does not claim exact quantization at finite drive speed or finite k mesh. A near-gap-closing case may also require finer k and θ meshes. The JS module is exported separately from qmkit.js, as a prototype without Python/Rust/WASM/Julia/Wolfram parity.

## Reproducibility

```sh
node tests/js/topological-conveyor.test.mjs
```

The tests independently solve the complex two-state Schrödinger equation with fourth-order Runge–Kutta and trapezoid current integration, compare it against the Bloch propagator, verify time-step convergence, opposite pump orientations, trivial loop, gap closing, unitary norm, and successful/failed mission outcomes.

Illustrative solver results for δ=.65, Δ=1.15, b=0 (80 k points, dt=.025):

| Cycle duration | Direction | Q | Upper-band excitation |
|---|---:|---:|---:|
| 2 | forward | 0.672109 | 32.6979% |
| 40 | forward | 1.000202 | 0.0680% |
| 120 | forward | 1.000292 | 0.00605% |
| 40 | reverse | −1.000202 | 0.0680% |

For b=1.6 and T=40, the separate band index is 0, but Q≈0.0142 rather than exactly zero. For b=1.15 the loop touches a gap closure; no topological index is asserted.

## Engineering

The standalone gallery page is intentionally not included in the common demo registry or generated browser bundles; it is packaged by the existing gallery builder as a special page. Its static SVG card illustrates the game layout. All simulation and scoring remain separable from the browser view. The production physics module has zero DOM dependencies. As a page of its own it has no address for a frame, no slide component and no settings in the documentation, which the registered demos have.

## Browser smoke

Chromium 158 headless on Linux (actual JS/CSS, local HTTP). At 1280×900: failed initial attempt; then all three missions completed in order (+0.994, −0.994, +1.952 transported particles; 0.58%, 0.41%, 1.06% final excitation). At 390×844 touch context: mission 1 completed, mobile launch moved the live plot into view, next assignment unlocked, no horizontal overflow. No page JavaScript errors. This is a browser emulation, not a physical phone or Safari test.

The review before merging played all three missions again in WebKitGTK on Linux, and worked the transport out a second way: a ring of 40 cells in real space with every orbital of the lower band filled, counting the current through the cell boundaries. Charge and excitation agree to about 2 parts in 10,000 for the runs of the table and of the missions.
