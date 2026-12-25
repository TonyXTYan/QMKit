# Hofstadter butterfly

[Hofstadter butterfly](https://tonyxtyan.github.io/QMKit/demo/hofstadter/) is a lab on this site. A particle hops on a square lattice in a uniform magnetic field. The allowed energies, plotted against the flux through one plaquette, are the Hofstadter butterfly. In a gap the states at the edge run one way only, and a packet on that edge goes round a cut.

`demos/hofstadter.js` holds the lattice, the launch and the picture. $\hbar = J = a = 1$.

## The lattice

Landau gauge $A = (+By, 0, 0)$. A hop to the right at height $y$ carries the Peierls phase $e^{+i 2\pi \alpha y}$, with $\alpha = \Phi/\Phi_0$ the flux through one plaquette. A positive $\alpha$ is a field into the page for a positive charge. A hop up carries none. Sites that have been cut out are gone from the Hamiltonian.

A slider value within half a step of $1/6$, $1/5$, $1/4$, $1/3$ or $2/5$, or of one of those with the sign reversed, is worked as that exact fraction. Otherwise the flux is the number on the slider. A press on the butterfly is rounded to the slider's step of $0.01$.

The wave is stepped by a Chebyshev expansion of $e^{-iH\Delta t}$ of order 12, with $\Delta t = 0.15$. The norm stays 1, and a step back undoes a step.

## Gaps and the edge

At a rational flux $p/q$ the bands are the eigenvalues of the Harper matrix of the magnetic cell. The Chern number is counted as $\partial n/\partial\alpha$. The gap with Chern number $+1$ at positive flux, and $-1$ at negative flux, stays open for every flux between $0$ and $1/2$. At $\alpha = p/q$ it is the gap above band $p$, from $r = qs + pt$ with $|t| \le q/2$. The sign of the Chern number is the way the edge current runs: for $+1$, to the right along the top.

An edge packet is built from a top-edge state of a strip, in that gap, when $0.08 \le |\alpha| \le 0.45$. Its speed along the strip is the average of $2\sin(k_x - 2\pi\alpha y)$, so it cannot pass 2. Outside that range the gap may still be open, but the edge state is wider than the 24 rows, and the launch is a plain packet on the boundary. At $\alpha = 1/2$ the gap is closed.

A bulk packet is a Gaussian in the interior. It is not a state of one magnetic band, and its mean energy may lie in a gap.

## The butterfly

The picture of the spectrum samples every reduced fraction with denominator up to 22, across the magnetic Brillouin zone. At half flux the two energies are $\pm 2\sqrt{\cos^2 k_x + \cos^2 k_y}$, so they stay inside $\pm 2\sqrt{2}$. With no flux the square lattice runs from $-4$ to $4$.

## What is checked

`node tests/js/demos/hofstadter.test.mjs` checks that the Hamiltonian is Hermitian, that a hop to the right carries $e^{+i 2\pi \alpha y}$, that the step keeps the norm and a step back undoes it, that the butterfly is even in the flux, that an edge packet at $+1/4$ runs right and at $-1/4$ runs left, that the gap with Chern number $\pm 1$ carries the packet at fluxes such as $0.24$ and $0.4$, that a notch is gone round at $1/4$ and not at flux 0, and that a slider value $0.33$ is worked as $1/3$.

[SymPy](../tests/symbolic/hofstadter.py) derives the hop, the half-flux matrix and its dispersion, the Hellmann–Feynman slope and the gap labels. [The same in the Wolfram Language](../tests/symbolic/hofstadter.wls) is a second opinion, and nothing here rests on it.

[Lean](../lean/QMKitChecks/Hofstadter.lean) proves the conjugate hop, the reversal of the flux, the bound $|E| \le 4$ with no field, the cosine identity behind the half-flux energies and $|E| \le 2\sqrt{2}$, and that $|t| \le q/2$ picks $t = 1$ for the gap above band $p$ at $1/4$ and at $2/5$. Those theorems are about the formulas, not about the rounding of the code. The half-flux matrix itself is diagonalised in the SymPy file.

## Where it stops

Interactions, disorder, next-nearest hops, and a lattice small enough that the two edges meet, are left out. Cutting a site drops the amplitude that was there and scales the rest back to norm 1. A cut that would leave almost none of the particle is refused. A cut made by hand stays when the flux changes. Choosing a lattice preset replaces it.
