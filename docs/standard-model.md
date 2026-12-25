# Standard Model Feynman diagrams

[Standard Model Feynman diagrams](https://tonyxtyan.github.io/QMKit/demo/standard-model/) is a lab of the seventeen particles, the listed interaction vertices, a handful of tree-level and one-loop amplitudes, and a sandbox in which those vertices can be joined. This page says what is computed, what is assumed, and where the model stops.

```js
import { evaluate, checkVertex, sigmaMuMuQED } from "./demos/parts/qft.js";
evaluate({ process: "mumu", energy: 91.2, angle: 90, scale: -1 }).sigma; // about 1980 pb on the Z pole, beams' photons left out
checkVertex("ffg", "e").ok;                                              // true
sigmaMuMuQED(1000);                                                      // QED, massive muons
```

## The lab

`demos/standard-model.js` has the settings and the words, `demos/parts/qft.js` the particles and amplitudes, and `demos/parts/feynman-sandbox.js` the sandbox. Four views share one canvas.

| | |
|---|---|
| Particles | the seventeen fields, their PDG 2024 masses, and the Lagrangian sector that is lit |
| Vertices | nineteen three- and four-point couplings, with the conservation checks that apply |
| Processes | $`e^+e^- \to \mu^+\mu^-`$, Bhabha with $`\gamma`$ and $`Z`$, Compton, the $`\gamma/Z`$ $R$-ratio, $`H \to \gamma\gamma`$, $`H \to b\bar b`$, vacuum polarisation and Schwinger's $`a_e`$ |
| Sandbox | drag a vertex onto spacetime, snap a free matching leg, and read the diagram |

Time runs to the right. A fermion arrow follows fermion flow. Each leg joins at most one propagator. Loops are counted by $`L = I - V + C`$, with $`C`$ the number of connected pieces. An $s$-like or $t$-like label is a drawing schematic: a Mandelstam channel needs assigned external momenta.

The physical Higgs card shows $`T_3 = -1/2`$ and $`Y = 1`$ as quantum numbers of the unbroken doublet, not as conserved charges of the broken vacuum. Higgs vertices report that $`T_3`$ is not used.

## Charges and channels

For a left-handed field, $`Q = T_3 + Y/2`$. The listed vertices cancel $`Q`$, $`B`$ and $`L`$. For equal-mass two-to-two scattering in the centre of mass, $`s + t + u = 4m^2`$.

These identities are [proved in Lean](proofs.md#the-standard-model-lab) in [`StandardModel.lean`](../lean/QMKitChecks/StandardModel.lean): Gell-Mann–Nishijima for $`u`$, $`d`$, $`e`$ and $`\nu`$; cancellation at the QED, charged-current and neutral-current vertices; Mandelstam's sum; and the loop count of a tree and of one loop.

## Amplitudes

Away from the $`Z`$, massless QED gives

```math
\frac{d\sigma}{d\Omega} = \frac{\alpha^2}{4s}(1 + \cos^2\theta), \qquad \sigma = \frac{4\pi\alpha^2}{3s}.
```

Bhabha scattering at $`90^\circ`$ is $`\frac94 \alpha^2/s`$ in QED; on the $`Z`$ pole the same angle includes $`Z`$ exchange. Like-chirality $`s`$ and $`t`$ amplitudes interfere; unlike-chirality amplitudes do not. The hadron $`d\sigma/d\Omega`$ is the sum of the open quark channels, and each quark turns on with $`\beta(3-\beta^2)/2`$. The quark–gluon vertex is $`+i g_s \gamma^\mu T^a`$, matching $`D_\mu = \partial_\mu - i g_s T\cdot G`$. The $`Z`$ coupling uses $`\sqrt2 G_F m_Z^2`$ and $`\sin^2\theta_\mathrm{eff} = 0.2315`$. Klein–Nishina tends to Thomson's $`\frac{8\pi}{3} r_e^2`$ as the photon energy goes to 0. Schwinger's leftover integral is $`(\alpha/\pi)\int_0^1 x\,dx = \alpha/(2\pi)`$. The leading Uehling term is $`-(\alpha/15\pi)\,q^2/m^2`$. The Higgs fermion triangle tends to $`A_{1/2}(0) = 4/3`$.

[SymPy](../tests/symbolic/standard-model.py) derives these closed forms from the angular integrals and Feynman-parameter moments, then holds the lab's numbers against them. The [Wolfram Language](../tests/symbolic/standard-model.wls) finds the same identities a second time. Lean proves the algebraic steps that turn those integrals into the quoted limits.

On the $`Z`$ pole the lab gives about 1980 pb for $`e^+e^- \to \mu^+\mu^-`$ and $`R \approx 20.8`$. Photons radiated by the beams are left out. $`\Gamma(H \to b\bar b)`$ uses $`m_b(m_H) = 2.8`$ GeV. These numbers are checked in `tests/js/demos/standard-model.test.mjs`.

## Where it stops

Tree-level amplitudes, plus one-loop QED vacuum polarisation, the Schwinger vertex, and the leading $`H \to \gamma\gamma`$ loops. No hadronisation, neutrino masses, or photons radiated by the beams. The sandbox checks listed couplings and fermion flow; it does not evaluate the assembled amplitude as a number.
