# Seven quantum revolutions in 30 seconds

A film for QMKit, on one [TeXCast](https://github.com/TonyXTYan/TeXCast) slide. QMKit works out every scene, and LaTeX sets every word on it. Colour is the phase of the wave throughout, as in the labs, and
what has no phase is grey or white.

| | What you see | What works it out | Settings and size |
|---|---|---|---|
| **Wave–particle duality** | A packet meets two slits, and dots build up fringes | the wave of the [double-slit lab](https://tonyxtyan.github.io/QMKit/demo/double-slit/), `evolve2d`, on 256 × 256 points | Dots are drawn from what the screen absorbs. The first 60 are of the flight that is shown, the other 3540 of later ones |
| **Superposition** | The states of one hydrogen atom are added up, level by level from $n = 1$, and make a cat | `hydrogen`: all 4,900 states with $n \le 24$, each with its share $\langle n\ell m\vert\mathrm{cat}\rangle$ | The cat was chosen, and 98% of it is in these states: see below |
| **Measurement** | A look at an atom in that state finds its electron at one place. 30,000 looks at 30,000 such atoms draw the cat | Born's rule, with seeded chance: places drawn from \|ψ\|² of that same sum | The dots are grey, since a look says nothing of the phase |
| **Entanglement** | Pairs of spins, two dials, and $S$ as 10,000 pairs are counted | the run of the [Bell test lab](https://tonyxtyan.github.io/QMKit/demo/bell/), `bell` | $S = 2.79 \pm 0.03$. The line starts at the 100th pair, and the shade is one standard error |
| **Quantum fields** | A sheet that is never still, and two ripples that leave its middle | `field.scalar`, turning every wave at its own ω | See below |
| **Gauge fields** | An electron's phases are turned by a different angle at each place. A field $A = \nabla\chi$ makes up for it, and its ripple is the photon of a Feynman diagram | the electron, its copy and $A$ of the [Symmetry lab](https://tonyxtyan.github.io/QMKit/demo/symmetry/), and [`js/gauge.js`](../../../js/gauge.js) for how many fields a symmetry asks for: 1, 3 and 8 | The copy's \|ψ\|² stays on the electron's to 1 part in 10¹² |
| **Quantum information** | A cat, a state of 12 qubits, is teleported from one side to the other and back | the cat of the [Teleportation lab](https://tonyxtyan.github.io/QMKit/demo/teleportation/), `teleport` and what one side's qubits hold by themselves | Each trip uses up 12 fresh pairs and sends 24 bits. The cat is never whole on both sides: see below |

[`revolutions.test.mjs`](../../../tests/js/demos/revolutions.test.mjs) checks all of these.

## What is a picture only

- **The ways from one scene to the next.** Dots that leave the screen and gather in the nucleus of an atom, lights that run together into the source of pairs, a beam that becomes a field, arrows that line up into a photon, gluon lines that
  straighten into eight of the twelve pairs are no physics. In [`film.js`](film.js) they are marked `JOIN`.
- **The Feynman diagrams** are drawn and not computed here. The first one is e⁻e⁺ → γ → μ⁻μ⁺. SU(2) then has three of them and SU(3) eight, one for each field, and
  each exchanges one boson: they are kinds of the same process, and not a process with eight gluons. Their outer lines have no names, since those stand for whatever carries that charge. That a photon is a ripple of $A$ is the
  idea behind the picture. The $A$ on the sheet itself has no strength: it only makes up for the turned phases, and pushes nothing.
- **Light and shade.** The cat of hydrogen is fog that is thick where \|ψ\|² is, with a lamp on one side. The dots are lit by the slope of \|ψ\|² where they are, and near ones hide far ones.
- **Seeing the state.** No single run shows the cat of 12 qubits. A look at them finds one pixel, with the chance |ψ|², and the colours, which are phases, never show. The film draws the state itself, each pixel as
  bright as its chance. Turned in the sandbox, the pixels rise as columns, as high as the root of it.
- **The way between the two sides.** A line is a pair and two dots are the two bits, full for 1 and open for 0. That the bits take about half of the trip is chosen for the eye. How the pairs got there is not shown.
- **Speeds.** Each scene has a clock of its own, chosen for the eye.

## The cat in the atom

The cat is a wavefunction that somebody chose: \|ψ\| is 1 inside it, and the phase is the hue of its fur, eyes and nose. The share of the state $\vert n,\ell,m\rangle$ is $\langle n\ell m\vert\mathrm{cat}\rangle$, and the film adds up
the states with these shares, all of a level at once. What it shows is that sum and not the cat itself. Levels up to 5 hold 2% of the cat, up to 14 72%, and up to 24 98%, by $\vert\langle\mathrm{cat}\vert\psi\rangle\vert^2$ with both of length 1. More levels
would not bring all of the rest, since the bound states leave out those of a free electron.

The atom has to be large. At the distance $r$ from the nucleus a bound electron has no wave shorter than $2\pi\sqrt{r/2}$ Bohr radii, a smaller part of a larger cat. This one is 800 Bohr radii tall, 42 nm, and the nucleus is behind its nose,
where the finest parts are.

The picture draws back while the levels are counted, because a state of level $n$ reaches about $2n^2$ Bohr radii: 2 at first, and 1,152 at the end. The line beside the cat gives the scale. While level $n + 1$ comes, the sum holds a growing share of it.

The clock of the atom stands still. If it ran, every level would turn its phase at a rate of its own, and after 7.5 fs only half of the cat would be left, by $\vert\langle\psi(0)\vert\psi(t)\rangle\vert^2$.

## The cat that is sent

Its 64 × 64 pixels are the 4,096 amplitudes of 12 qubits. The sender measures them one after another, each with her half of a pair, and her answers, two bits each, are drawn by seeded chance. Each square shows what the qubits on that side hold by themselves,
worked out from the whole state. Colour is one part of it, the one in which the qubits that are gone would all be found in |0⟩ + |1⟩, and the rest is grey, as in the lab.

- A measured qubit is gone from the sender's picture, so by the time all 12 are measured nothing of the cat is left there.
- The receiver has the cat then, but scrambled in one of 4¹² ways, and only the bits say which. The film shows the way that this run's answers give. He puts each qubit right as its two bits come.
- So nothing is copied, and nothing goes faster than the bits.

The pairs in the film are perfect. In the sandbox they can be worn, and then every trip takes its share of the cat, or the bits can get lost, and then no trip brings it.

## The sandbox

[`revolutions.html`](https://tonyxtyan.github.io/QMKit/revolutions/) is the same film, drawn live in the browser. **Play** runs it through, and **Pause and explore**, or P on any of these buttons, stops it anywhere. A drag then turns the camera, a panel has sliders for the scene, a link leads to its lab, and **Carry on** goes on from there with the film's own
values. At the end the cat goes on back and forth.

**‹** and **›**, in the panel or in the bar at the top, go to the scene before and the scene after. While the film plays, it plays on from there. Otherwise it stands at the moment of that scene
at which its sliders show most, such as the middle of the slits' interference and not the empty screen after it. A slider that is moved at a second at which it would change little or nothing
takes the film to that moment too. *Reset* takes the sliders back and leaves the film where it stands.

**Customise**, or E, brings the panel back after it was closed. It stands beside the picture or under it, wherever it leaves the larger picture in that window, so it covers nothing. It takes the same room in every scene, and **‹** and **›** stay where they are from one scene to the next.

| Scene | What can be changed |
|---|---|
| Wave–particle duality | the slits' distance, the wavelength |
| Superposition | the highest $n$, and the atom's clock, from 0 to 30 fs |
| Measurement | the number of looks |
| Entanglement | the quality of the pairs, from 0 to 100%, and the angle by which one side's dial is turned |
| Quantum fields | the particles in a ripple, and their mass |
| Gauge fields | how far the phases are turned |
| Quantum information | the quality of the pairs, from 50% on the first trips and 90% on the last, because every trip takes its share, and whether the bits get through |

Everything changed is worked out anew, by the same functions as the film. The panel is TeXCast's own, so E opens it on any scene, and the arrow keys step the deck as usual.

## Keeping up with the clock

The live version has to work out and draw each picture in about 16 ms, on whatever computer it is opened.

- **Before it plays.** Three threads work out the flight through the slits, the cat's 4,900 shares and the electron, so the page stays awake. The slits' 750 steps go through the passes of [`rust/qmkit-rows`](../../../rust/qmkit-rows), WebAssembly with
  SIMD, and give the same wave to 1 part in 10¹² in a third of the time. Where a page allows no threads or no WebAssembly, it does the same work by itself.
- **The sum of the states** goes one coordinate after another: over $n$, then over $\ell$, then over $m$. That is 5 million products for all 4,900 states and any time on the atom's clock, so nothing has to be kept for each level. The last two sums run
  on the graphics card, straight into the fog's texture. They agree with double precision to 1 part in 2,000. The film itself is summed on the processor, which reads between 72 angles, and differs from the card by 1.4%.
- **The picture's quality** follows the frame rate, in six steps from the film's own to 0.3 of the pixels along each side, half of the points in the fog and a coarser sheet. The numbers stay as they are, and words and lines stay sharp. A few pictures drawn out
  of sight find the step to start with. If a coarser picture brings no more frames, as on a screen that shows only 30 a second, the finer one comes back. A picture
  that stands is drawn once more at a finer step.
- **A video instead.** A computer that needs more than 12 seconds to work out the scenes, or shows fewer than 15 pictures a second at the coarsest step, plays the film as a video, and so does a browser with no WebGL 2. **Try it live** goes back to the drawing. The deck's
  parameter `film` is the video's address, `quantum-revolutions.mp4` beside the page. If it is not there, the drawing plays as well as it can.

On a machine with four processors and no graphics card the scenes were ready after 1.5 seconds, where it had been 6, and the slowest scene went from 0.65 seconds a picture to 0.045 at the coarsest step.

## The sheet

The field is free and has a mass, with ħ = c = 1. The grey jitter is one draw from the Wigner function of the vacuum, which for a free field is Gaussian and positive. The equation of the field carries it along as it stands, so at every moment the
sheet is a fair draw from the vacuum, with $`\langle\varphi^2\rangle = \sum_k 1/2\omega_kA`$ over the waves that are kept. Those shorter than 2.2 units are left out, or the jitter would hide all else. The two ripples are coherent states with 45 particles each on average. They
are switched on in half a second, and from then on nothing is done to them.

## Making it

The component has to be one plain script, and TeXCast does the rest. The film takes Chrome or Chromium, Node and ffmpeg, and about 20 minutes without a graphics card.

```sh
tools/build_wasm.sh demos/gpu/wasm
node tools/bundle.mjs --one examples/texcast/revolutions/film.js examples/texcast/build/revolutions/film.js --rows demos/gpu/wasm/rows-simd.wasm
path/to/texcast/tools/texcast -m slides -o examples/texcast/build/revolutions -A mp4,hold=0,fps=50,width=1920 examples/texcast/revolutions/revolutions.tex
```

Without Rust, leave out the first line and `--rows`: all is the same then, and the slits take three times as long.

The front page has a smaller copy, 1280 × 720, and a still, both on the branch [`assets-only`](https://github.com/TonyXTYan/QMKit/tree/assets-only): "Writing a lab" in [`docs/demos.md`](../../../docs/demos.md) says how they get there.

**Play with it** under that copy opens the live version, <https://tonyxtyan.github.io/QMKit/revolutions/>, at the second the film was at, `?t=7.4`, stopped and with the sliders at hand. Without `?t` it plays by itself, unless the reader's system asks for less motion.
`revolutions.html` is on `assets-only` too, as `films/quantum-revolutions.html`, and [`tools/film_page.mjs`](../../../tools/film_page.mjs) gives it the head of a page of the site. So a change to the code here shows there only after the deck is made again and put on that branch, in the same way.

The same gives `revolutions.html`, a deck that plays a scene with each press, or all of them, and a PDF with a page for each. It needs WebGL 2, and a second or two at the start to work out the scenes. For slow computers, put the video beside it as `quantum-revolutions.mp4`.

| | |
|---|---|
| [`revolutions.tex`](revolutions.tex) | the deck: titles, formulas and labels, and when each scene runs |
| [`physics.js`](physics.js) | the numbers of each scene, from QMKit, without any drawing |
| [`hydrogen-cat.js`](hydrogen-cat.js) | the cat, its shares in the states of hydrogen, and their sum |
| [`fast-steps.js`](fast-steps.js) | the steps of the slits' wave through the passes in Rust |
| [`ready.js`](ready.js) | what is worked out before the film plays, in threads of its own |
| [`pace.js`](pace.js) | how good the picture may be on this computer |
| [`places.js`](places.js) | where the cat stands |
| [`film.js`](film.js) | the scenes, the camera's path and the component |
| [`sandbox.js`](sandbox.js) | the live deck's buttons: play, pause, carry on, and the way to the labs |
| [`stage.js`](stage.js) | what draws a sheet, dots, columns, glass and fog |
