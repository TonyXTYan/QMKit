# Seven quantum revolutions in 30 seconds

A film for QMKit, on one [TeXCast](https://github.com/TonyXTYan/TeXCast) slide. QMKit works out every scene, and LaTeX sets every word on it. Colour is the phase of the wave throughout, as in the labs, and
what has no phase is grey or white.

| | What you see | What works it out | Settings and size |
|---|---|---|---|
| **Wave–particle duality** | A packet meets two slits, and dots build up fringes | the wave of the [double-slit lab](https://tonyxtyan.github.io/QMKit/demo/double-slit/), `evolve2d`, on 256 × 256 points | Dots are drawn from what the screen absorbs. The first 60 are of the flight that is shown, the other 3540 of later ones |
| **Superposition** | The states of one hydrogen atom are added up, level by level, and make a cat | `hydrogen`: all 4,900 states with $n \le 24$, each with its share $\langle n\ell m\vert\mathrm{cat}\rangle$ | The cat was chosen, and 98% of it is in these states: see below |
| **Measurement** | A look at an atom in that state finds its electron at one place. 30,000 looks at 30,000 such atoms draw the cat | Born's rule, with seeded chance: places drawn from \|ψ\|² of that same sum | The dots are grey, since a look says nothing of the phase |
| **Entanglement** | Pairs of spins, two dials, and $S$ as 10,000 pairs are counted | the run of the [Bell test lab](https://tonyxtyan.github.io/QMKit/demo/bell/), `bell` | $S = 2.79 \pm 0.03$. The line starts at the 100th pair, and the shade is one standard error |
| **Quantum fields** | A sheet that is never still, and two ripples that leave its middle | `field.scalar`, turning every wave at its own ω | See below |
| **Gauge fields** | An electron's phases are turned by a different angle at each place. A field $A = \nabla\chi$ makes up for it, and its ripple is the photon of a Feynman diagram | the electron, its copy and $A$ of the [Symmetry lab](https://tonyxtyan.github.io/QMKit/demo/symmetry/), and [`js/gauge.js`](../../../js/gauge.js) for how many fields a symmetry asks for: 1, 3 and 8 | The copy's \|ψ\|² stays on the electron's to 1 part in 10¹² |
| **Quantum computing** | A circuit of 12 qubits, and beside it its state, which ends as a cat | a quantum Fourier transform on the cat of the [Teleportation lab](https://tonyxtyan.github.io/QMKit/demo/teleportation/), gate by gate: 6 Hadamard gates, 15 controlled phases and 3 swaps on each half of the qubits | The 4,096 amplitudes are the pixels. What goes in is the cat with the transform undone, and the last swaps bring it out exactly. The gates are in `physics.js`, checked against the sum itself and against `shor.register` |

[`revolutions.test.mjs`](../../../tests/js/demos/revolutions.test.mjs) checks all of these.

## What is a picture only

- **The ways from one scene to the next.** Dots that leave the screen and gather in the nucleus of an atom, lights that run together into the source of pairs, a beam that becomes a field, arrows that line up into a photon, gluon lines that
  straighten into the wires of eight of the qubits, and the cat that moves over the name are no physics. In [`film.js`](film.js) they are marked `JOIN`.
- **The Feynman diagrams** are drawn and not computed here. The first one is e⁻e⁺ → γ → μ⁻μ⁺. SU(2) then has three of them and SU(3) eight, one for each field, and
  each exchanges one boson: they are kinds of the same process, and not a process with eight gluons. Their outer lines have no names, since those stand for whatever carries that charge. That a photon is a ripple of $A$ is the
  idea behind the picture. The $A$ on the sheet itself has no strength: it only makes up for the turned phases, and pushes nothing.
- **Light and shade.** The cat of hydrogen is fog that is thick where \|ψ\|² is, with a lamp on one side. The dots are lit by the slope of \|ψ\|² where they are, and near ones hide far ones.
- **Seeing the state.** No single run shows the cat. A look at the 12 qubits finds one pixel, with the chance |ψ|², and the colours, which are phases, never show. The film draws the amplitudes themselves, each as a column as high as |ψ|, and
  the brightest stop at 1.6 times the root mean square.
- **Speeds.** Each scene has a clock of its own, chosen for the eye.

## The cat in the atom

The cat is a wavefunction that somebody chose: \|ψ\| is 1 inside it, and the phase is the hue of its fur, eyes and nose. The share of the state $\vert n,\ell,m\rangle$ is $\langle n\ell m\vert\mathrm{cat}\rangle$, and the film adds up
the states with these shares, all of a level at once. What it shows is that sum and not the cat itself. Levels up to 5 hold 2% of the cat, up to 14 72%, and up to 24 98%, by $\vert\langle\mathrm{cat}\vert\psi\rangle\vert^2$ with both of length 1. More levels
would not bring all of the rest, since the bound states leave out those of a free electron.

The atom has to be large. At the distance $r$ from the nucleus a bound electron has no wave shorter than $2\pi\sqrt{r/2}$ Bohr radii, a smaller part of a larger cat. This one is 800 Bohr radii tall, 42 nm, and the nucleus is behind its nose,
where the finest parts are.

The clock of the atom stands still. If it ran, every level would turn its phase at a rate of its own, and after 7.5 fs only half of the cat would be left, by $\vert\langle\psi(0)\vert\psi(t)\rangle\vert^2$.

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

The same gives `revolutions.html`, a deck that plays a scene with each press, and a PDF with a page for each. It needs WebGL 2, and it stops for a few seconds where it works out the cat of hydrogen.

| | |
|---|---|
| [`revolutions.tex`](revolutions.tex) | the deck: titles, formulas and labels, and when each scene runs |
| [`physics.js`](physics.js) | the numbers of each scene, from QMKit, without any drawing |
| [`hydrogen-cat.js`](hydrogen-cat.js) | the cat, its shares in the states of hydrogen, and their sum |
| [`film.js`](film.js) | the scenes, the camera's path and the component |
| [`stage.js`](stage.js) | what draws a sheet, dots, columns and glass |
