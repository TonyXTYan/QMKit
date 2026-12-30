# Seven quantum revolutions in 30 seconds

A film for QMKit, on one [TeXCast](https://github.com/TonyXTYan/TeXCast) slide. QMKit works out every scene, and LaTeX sets every word on it. Colour is the phase of the wave throughout, as in the labs, and
what has no phase is grey or white.

| | What you see | What works it out | Settings and size |
|---|---|---|---|
| **Wave–particle duality** | A packet meets two slits, and dots build up fringes | the wave of the [double-slit lab](https://tonyxtyan.github.io/QMKit/demo/double-slit/), `evolve2d`, on 256 × 256 points | Dots are drawn from what the screen absorbs. The first 60 are of the flight that is shown, the other 3540 of later ones |
| **Superposition** | Two still rings, added up, make a lump that goes round | `hydrogen`: \|3, 2, 2⟩ and \|4, 3, 3⟩ on the plane through the nucleus | Height is \|ψ\|. The lump goes round at $(E_4 - E_3)/\hbar$, and the colours turn at their true rates beside it |
| **Measurement** | 45 atoms in that state, each found in one ring or the other | Born's rule, with seeded chance | 26 are found with $n = 3$ and 19 with $n = 4$, where 22.5 are expected of each |
| **Entanglement** | Pairs of spins, two dials, and $S$ as 10,000 pairs are counted | the run of the [Bell test lab](https://tonyxtyan.github.io/QMKit/demo/bell/), `bell` | $S = 2.79 \pm 0.03$. The line starts at the 100th pair, and the shade is one standard error |
| **Quantum fields** | A sheet that is never still, and two ripples that leave its middle | `field.scalar`, turning every wave at its own ω | See below |
| **Gauge fields** | An electron's phases are turned by a different angle at each place. A field $A = \nabla\chi$ makes up for it, and its ripple is the photon of a Feynman diagram | the electron, its copy and $A$ of the [Symmetry lab](https://tonyxtyan.github.io/QMKit/demo/symmetry/), and [`js/gauge.js`](../../../js/gauge.js) for how many fields a symmetry asks for: 1, 3 and 8 | The copy's \|ψ\|² stays on the electron's to 1 part in 10¹² |
| **Quantum computing** | 256 amplitudes, of which one grows | `grover.search`, the search of the [Grover lab](https://tonyxtyan.github.io/QMKit/demo/grover/), between whole steps too | 12 steps find 1 of 256 with 99.99% |

[`revolutions.test.mjs`](../../../tests/js/demos/revolutions.test.mjs) checks all of these.

## What is a picture only

- **The ways from one scene to the next.** Dots that leave the screen and gather into rings, lights that run together into the source of pairs, a beam that becomes a field, arrows that line up into a photon, gluon lines that
  straighten into the wires of qubits, and the last column that shrinks to a dot are no physics. In [`film.js`](film.js) they are marked `JOIN`.
- **The Feynman diagrams** are drawn and not computed here. The first one is e⁻e⁺ → γ → μ⁻μ⁺. The next two have no names on their outer lines, since those stand for whatever carries that charge. That a photon is a ripple of $A$ is the
  idea behind the picture. The $A$ on the sheet itself has no strength: it only makes up for the turned phases, and pushes nothing.
- **Tidying up** the 45 atoms, which only makes the two kinds easy to compare.
- **Speeds.** Each scene has a clock of its own, chosen for the eye.

## The sheet

The field is free and has a mass, with ħ = c = 1. The grey jitter is one draw from the Wigner function of the vacuum, which for a free field is Gaussian and positive. The equation of the field carries it along as it stands, so at every moment the
sheet is a fair draw from the vacuum, with $`\langle\varphi^2\rangle = \sum_k 1/2\omega_kA`$ over the waves that are kept. Those shorter than 2.2 units are left out, or the jitter would hide all else. The two ripples are coherent states with 45 particles each on average. They
are switched on in half a second, and from then on nothing is done to them.

## Making it

The component has to be one plain script, and TeXCast does the rest. The film takes Chrome or Chromium, Node and ffmpeg, and about 20 minutes without a graphics card.

```sh
node tools/bundle.mjs --one examples/texcast/revolutions/film.js examples/texcast/build/revolutions/film.js
path/to/texcast/tools/texcast -m slides -o examples/texcast/build/revolutions -A mp4,hold=0,fps=50,width=1920 examples/texcast/revolutions/revolutions.tex
```

The front page has a smaller copy, 1280 × 720, and a still, both on the branch [`assets-only`](https://github.com/TonyXTYan/QMKit/tree/assets-only): "Writing a lab" in [`docs/demos.md`](../../../docs/demos.md) says how they get there.

The same gives `revolutions.html`, a deck that plays a scene with each press, and a PDF with a page for each. It needs WebGL 2.

| | |
|---|---|
| [`revolutions.tex`](revolutions.tex) | the deck: titles, formulas and labels, and when each scene runs |
| [`physics.js`](physics.js) | the numbers of each scene, from QMKit, without any drawing |
| [`film.js`](film.js) | the scenes, the camera's path and the component |
| [`stage.js`](stage.js) | what draws a sheet, dots, columns and glass |
