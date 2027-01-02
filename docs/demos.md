# Using and writing labs

This page is for those who write code with the labs, or new ones. To put one in a page or on a slide, start with [In your own page or slides](embed.md).
In code and file names a lab is called a `demo`, its first name, because other pages and slides use those.

A lab is one file in `demos/`. It holds three things that can be used apart:

| Layer | What it is | Needs |
|---|---|---|
| physics | `js/qmkit.js`, the library | nothing |
| simulation | settings, a clock and a state, with no drawing: `run()` | nothing, so it runs in Node or a worker |
| view | pictures of a simulation: `mount()` in a page, `still()` as SVG | a page only for `mount()` |

Load whichever fits. Neither needs a build step.

```html
<script type="module">
  import { mount } from "./demos/index.js";      // modules
</script>

<script src="dist/qmkit-demos.js"></script>      <!-- or one plain script, also from a folder: window.QMKitDemos -->
<script src="dist/qmkit.js"></script>            <!-- the library alone: window.QMKit -->
```

## In a page

```js
const view = mount(element, "tunnelling", { params: { height: 8 }, theme: "light", caption: true });
```

`element` needs a size. Everything else is optional. Any number of labs can share a page.

| Option | |
|---|---|
| `params` | settings by name; a wrong name or value is refused with a list of what there is |
| `time` | stand at this time. Without it the lab plays |
| `play` | whether it plays; `false` by itself where the reader has asked for less motion |
| `speed` | how fast it plays, against its usual pace |
| `seed` | a whole number. The same settings, seed and time give the same picture every time |
| `theme` | `"dark"` or `"light"`, either with more contrast as `"dark-contrast"` or `"light-contrast"`, or [a style of your own](#the-look) |
| `picture` | `"stage"`, or another that the lab has, such as `"chart"` |
| `units` | lay the picture out this many points wide, so that its words scale with it. Otherwise they keep their size |
| `system`, `scale` | the units that its numbers are shown in, `"natural"`, `"usual"`, `"si"` or `"atomic"`, and what a 1 of the lab stands for in them, for a lab that has a choice: [Which units it shows](#which-units-it-shows) |
| `yaw`, `pitch`, `above`, `closer` | where a 3D picture is seen from: radians, 0 to 1 towards straight above, and how many times as large as at first, from 1 to 6, for a `surface` or a `cloud` |
| `buttons`, `caption` | `true` for the lab's buttons on the picture, and for a sentence under it |
| `sound` | `true` starts with the sound on, for a lab that has any. Browsers let nothing sound before a press, so it is heard from the reader's first one. Without it a lab is silent until its loudspeaker button is pressed, and `false` leaves that button out |
| `hint` | `true` for a few words, soon gone, that a lab which needs its sound is best with the sound on |
| `hints` | `true` writes on the picture what a hand can do there, until a hand has done something: the lab's own `hint`, or how a 3D picture is turned. It needs `buttons` |
| `hands` | `false` leaves pointers and keys alone |
| `watch` | the element whose being on screen keeps it running |
| `worker` | `false` keeps heavy work on the page's thread |
| `quality` | how finely it is drawn: `"lowest"`, `"low"`, `"medium"` or `"high"`. Without it `"auto"`, which goes by how fast the frames come: [How finely it is drawn](#how-finely-it-is-drawn) |
| `known` | what `auto` found here on an earlier visit, as `view.found` gave it, so that it begins there |

| The view | |
|---|---|
| `set(params, { time })` | change settings, and where to stand |
| `play()`, `pause()`, `step(n)`, `reset({ seed })` | with a `seed`, that sample from now on; `null` goes back to another each time |
| `restore()`, `moved` | brings back every setting, the view and the start, as the lab opens, but for its sound; whether there is anything to bring back |
| `seek(t)` | go to a time; its promise is kept once that is on the screen, or once the view has been destroyed |
| `probe(t)` | stay at a time: whatever is set from now on, the picture goes on showing that time. See below |
| `params`, `t`, `end`, `playing`, `speed`, `readings`, `caption` | what it is doing; `readings` are numbers by name |
| `seed`, `took`, `worked` | what this run started from; the milliseconds its last frame took; whether something was done to it by hand |
| `using`, `resolved` | what works it out, `{ backend, grid, why }`; the settings with that in place of every `auto` |
| `quality = "low"`, `level`, `found` | what was chosen, or `"auto"`; the level that it is drawn on now; and what `auto` has settled on, `{ level }`, or `null` while it hasn't yet |
| `units = { system: "si", scale: "helium" }` | shows its numbers in other units |
| `sound = true` | switches the sound on, from a press of the reader's, or off |
| `theme = "light"`, `look({ yaw, pitch, above, closer })`, `turn(dyaw, dpitch)`, `resize()` | it follows its element's size by itself |
| `still({ width, height, theme })` | what shows now, as SVG text |
| `picture()`, `film()`, `record()` | what shows now as PNG, a film of the run, or a recording. See below |
| `show(element, "chart")` | another picture of the same run, elsewhere |
| `on("frame", f)`, `on("play", f)`, `on("sound", f)`, `on("theme", f)`, `on("quality", f)`, `on("units", f)`, `on("look", f)`, `on("hand", f)`, `on("gone", f)` | returns what stops the calls |
| `act(name, …)` | something the simulation can be told, such as the eraser's `measure` |
| `destroy()` | stops everything, frees the graphics memory and empties the element |

`panel(view, element)` adds the words, controls and figures the site shows, as plain elements with class names. Under them come "Share and
save", with four buttons and the films under them, and "Advanced", which starts out closed. `{ heading: "h1" }` after them makes the title
the page's own, and `{ more: false }` leaves the two out. With `{ column: true }` the title and the controls come first, one under the other, and the words
after them, for a narrow place beside the picture: that is how the site has it. `words`, `controls`, `numbers`, `sharing`, `advanced` and `saving` each make one of these alone.

"Share and save" (`demos/kit/share.js`) is the same in every lab: **Copy the link**, **Save the picture**, **Save the setup** and **Open a
setup**. A setup is a small JSON file with all of the lab's settings, the seed, the time if it stands still, the units and where it is seen
from. What was made by hand is in it where the lab has `byHand`. It says which kit and lab it is for, and goes through the same checks as an address when it is opened, with a button or by dropping it
on the picture. "Go back" takes the opening back.

## Keys

On a lab's own page P pauses and plays, R starts again, and the space bar presses the lab's main button, such as "Send a pulse", or pauses where there is none. S hides the settings and F fills the screen. The part "Keyboard
shortcuts" of the panel, after "Advanced", lists them with what the picture itself hears, and has a switch for those who speak to their computer: with it off, a key counts only while something in the lab has the focus.
`demos/keys.js` does all of this from the buttons that are there, so a new lab has it by itself. A button can also have a `key` of its own, as "Optimise" in the measurement lab has O.

## Advanced settings

Every lab has a setting or more for whoever wants to go further: how fine the grid is, how wide the packet, how many answers a detector
gets wrong, what a slip costs. In `demo.params` these
carry `advanced: true`, and that is all that sets them apart. `mount`, `run`, `still`, `film` and a slide take them by name like any other,
and only a panel keeps them in a part of their own. That part also has, for every lab, the seed, the speed, single steps, the readings by
the names that code uses, and all settings as text, which can be copied as a call of `mount()` or as a line for a TeXCast slide.

The WebXR scenes are pages of their own and not made by `mount`, so they bring such a part themselves. A scene lists
its own under `settings`, holds their values in `given` and takes others through `tune(values)`; `xr/page.js` does the rest.

## How finely it is drawn

A picture is drawn on one of four levels. They differ in the drawing alone: the physics, the grid of the simulation, the readings and the words are the same on all of them.

| Level | Pixels to a point | |
|---|---|---|
| `lowest` | half | a surface has a quarter of its triangles, and a ray through a cloud 40 steps for 72 |
| `low` | 1 | |
| `medium` | the screen's own, up to 2 | |
| `high` | the screen's own, up to 3 | for the many phones that have 3 |

A cloud, where every pixel is a walk through the atom, has fewer on each level: `dense` in its picture says how many on medium. A picture with words drawn into it keeps a pixel to a point on every
level, or nobody could read them.

`auto` begins on medium and watches the time from one frame to the next, `demos/kit/quality.js`:

- Below 45 frames a second for more than a second it goes down a level, and says so in a line once that has helped.
- Two levels down and no faster means that the picture is not what takes the time. It is the sums, or a phone that shows 30 frames a second to save its battery. Then it goes back to where it was.
- After some seconds in which every frame keeps up it tries the next level, and takes it back if frames come later than before. After two such tries it stays below until the lab is opened again.
- A hidden page, the first second, a new size, a change of settings and a picture that stands still don't count, and nothing changes while a picture is recorded.

Where the calculation is what takes the time, fewer pixels help nothing. So a view compares what each new frame took to work out with the time since the one before. Is the calculation the slow part, then
`auto` leaves the picture on medium, and the menu says so in place of the levels. It does the same where simpler pictures came no faster, and where all levels are the same on the screen, as for a picture with
words on a screen of one pixel to a point. `view.settledBy` tells which: `"sums"`, `"tried"`, `"one"` or `null`.

On the site the menu behind the circle has the setting. A level chosen there holds for every lab, and what `auto` finds is kept for each lab in the browser, where the kits share it. A slide is always drawn on
medium, since a deck may be filmed frame by frame, and films and stills go by the size that is asked for.

## How exactly it is worked out

A wave on a grid is off by something, and a finer grid costs far more work. The double slit and Aharonov–Bohm have that as a setting among their own, **Calculation**, with how far off each choice is.
It has no value of its own: each choice stands for `grid` and `steps`, which a link, a frame and a slide carry, and which are also under Advanced. Nothing here goes down by itself: a slow device shows fewer frames,
and the menu behind the circle then names this setting.

| Calculation | `grid`, `steps` | Work | Dots in 100 that land elsewhere | Dots in all |
|---|---|---|---|---|
| Automatic | `auto`, 1 | 1 on a processor | 1 to 4 | 6 % fewer to 3 % more |
| Fastest | `coarse`, 1 | 1/9 | 2 to 15, most with a short wave | 4 to 21 % fewer |
| Faster | `usual`, 2 | 1/2 | 1 to 4 | 6 % fewer to 2 % more |
| Finer | `fine`, 2 | 5 | fewer than 1 | up to 1 % fewer |

That is what came out for eighteen settings of the two labs, against a grid four times as fine as the usual one or, for eight of them, twice as fine: long and short waves, slits near and far, narrow and wide, one of
them and five, and flux in the coil. It is no bound for other settings. "Elsewhere" compares where the dots land that do reach the screen: half the sum of the differences between the two patterns, each taken as shares of
its own total. How many get there is the last column, and the narrowest slits are worse than it says: at a width of 0.5 the usual grid lets a third too few through, and below 0.9 the coarse one stops most of them. The
lab says so there. Where a graphics card has time for a finer grid, Automatic takes that.

Almost all of it is the grid's doing. On the usual one, a step four times as short moves about 1 dot in 1000. For that the absorbing edge, which also is the screen, has to take the same in the same time however long
a step is, as `demos/parts/sim.js` sees to. The mask of `absorbing_mask` by itself acts once in a step, so with shorter steps it takes more.

## Which units it shows

Many labs count in units of their own, such as $\hbar = m = 1$, where a number stands for any particle at once. Such a lab has a row **Units** under its settings: natural units, SI, atomic ones where they make sense, and
those that its field uses where they are not SI's. Outside natural units it also asks what it is about, and every size follows from that, by [`units.scaled` and `units.convert`](units.md#units):

| Labs | What is 1 in natural units | What it asks |
|---|---|---|
| Tunnelling, the double slit, Interpretations, the wavefunction sandbox, Fourier flight | $\hbar$, the mass and a length | what a length of 1 is, such as 1 nm for an electron or 1 µm for a helium atom |
| Aharonov–Bohm | $\hbar$, the electron's mass and a length | 1 nm or 10 nm |
| Quantum carpet | the width $L$ of the box and the revival period $T$ | which particle, in how wide a box |
| Bloch oscillations | the period $d$ of the lattice and the recoil energy $E_R$ | which atom, in which lattice. A force is then compared with the atom's weight |
| Hofstadter butterfly, topological conveyor | the hopping $J$ and $\hbar$ | how strong the hopping is |
| A cat state fading, feedback cooling, calming a condensate | the size $x_0$ of the ground state and $\hbar\omega$ | which atom or ion, in which trap |
| An atom and light trading a quantum | the coupling $g$ | how strong it is |
| The STIRAP courier | a time $\tau$ | 10 ns or 1 ns |
| A quantum field | $\hbar$ and $c$, with MeV and fm as its own units | nothing: what it shows has a size |

It changes the words beside the sliders, the figures and the time in "Stay at". The run, `view.params`, `view.readings`, the names and values in links and slides, and saved numbers stay in the lab's own units, and so does
what is drawn into a picture. A picture that has such numbers in it says `numbers: true`, and then says itself whose units they are while others are picked. In the lab's own units the
row says how large they would be, as in "If a length of 1 is 1 nm, for an electron, a time of 1 is 8.64 fs", and a number that can be typed is typed in the unit that shows. On the site a choice holds for every lab of all the kits, until somebody makes another, and the scale for every lab that has the same ones. A link that the page copies names the units and the scale, `units=si&scale=helium`, so whoever opens it sees the same, and
their own choice stays. A frame without them shows the lab's own.

### Which convention

Books differ in what they call the width of a packet, and in where the 2 of a Rabi frequency stands. A setting that says `as: "width"` or `as: "rabi"` has the convention behind its label, and the lab has a list under its settings to pick another, which then holds
for every lab. The conventions are in `demos/kit/conventions.js`, with the factors of [`conventions.convert`](units.md#conventions):

| Name | Choices, the first of them unless somebody picks another |
|---|---|
| `width` of a Gaussian $\lvert\psi\rvert^2$ | $\sigma$, its standard deviation; its full width at half height; its radius at $1/e^2$; its radius at $1/e$ |
| `rabi` | $\Omega$ in $H = \tfrac12\hbar\Omega\sigma_x$; $\Omega$ in $H = \hbar\Omega\sigma_x$ |

A lab may count another way itself: `as: ["width", Math.SQRT1_2]` says that 1 of its own is $1/\sqrt2$ of the first choice. A figure in `tell(frame, params, say)` is `say.as("rabi", value)`, in a lab that names it in `conventions: ["rabi"]`. As with the units, only words
change. A link names what it was made with, `conventions=width-fwhm`. `signature`, the sign that time has in the interval between two events, is for SRKit's labs, which take these files.

One prefix serves all lengths of a lab, and one all energies, so that a wall and the wave that comes at it can be compared.

## Numbers and formulas

Whatever a lab says can hold LaTeX between dollar signs: its words, its notes, the names of its settings, and what `tell()` gives. `demos/kit/tex.js` turns that into MathML, on the page and
when the site is built, so no other script is needed:

```js
const lab = {
  words: ["Every dot is found at a random place with probability $|\\psi|^2$."],
  notes: [["Method", String.raw`This solves $$i\,\partial_t\psi = -\tfrac12\nabla^2\psi + V\psi$$ in two dimensions.`]],
};
```

Two dollar signs on each side give a formula a line of its own. What a lab needs of LaTeX is there: letters, scripts, fractions, roots, brackets that grow, the usual functions and signs. Anything
else is an error, and `tests/js/tex.test.mjs` finds it before a reader does. That test also finds a formula that is typed as letters, or only half between dollar signs, in the words, notes and settings of any lab. Names of particles are no formulas and stay upright letters: e⁻ e⁺ → μ⁻ μ⁺. Numbers with their units, and symbols that stand by themselves, such as |ψ|² or a₀, need no mark. They are left as they are within a formula that is
typed without dollar signs, so that none is half set. A list that opens and a label for a screen reader can only have letters, and there `$2d^2/\lambda$` reads 2d²/λ.

The typeface is that of LaTeX itself, in `demos/fonts/`. On a page of your own without the site's styles, formulas are in whichever one its browser has for them.

## What works a lab out

A lab's physics can be done by QMKit in JavaScript, by QMKit in Rust as WebAssembly, and for some by the graphics card through WebGPU. The
setting `backend` picks one, and nearly every lab that uses the library has it, among the advanced ones:

| `backend` | |
|---|---|
| `js` | `js/qmkit.js`. Always there |
| `rust` | the library in Rust. The same numbers, to 9 digits or more. Its files are about 0.5 MB compressed, fetched when first needed. They are part of the site, and not of `dist/qmkit-demos.js` |
| `webgpu` | the wave stays on the graphics card: the double slit, Aharonov–Bohm, tunnelling and the quantum fluid. The photon pairs have the camera's picture made there, and the quantum field its poked sheet added up for each picture. The card counts in single precision, so the wave and the picture are off by about $10^{-5}$ of their peak |
| `auto` | what turns out best on the device, and where each lab starts |

`auto` decides by timing, not by the name of the device:

- Where there is a graphics card that the lab can use, the card does it, unless the lab is `easy`. With `grid: "auto"` the grid then gets finer, up to four times as many
  points each way, as long as a frame takes less than 8 ms and a new start less than 350.
- The eigenstate sandbox starts in Rust, which finds the states of a drawn shape in half the time or less.
- Otherwise JavaScript starts. If its start takes more than 25 ms or a frame more than 4, both do the same start and the same few frames once,
  and Rust goes on where it is at least a fifth faster.
- On a processor `grid: "auto"` is always the usual one. The coarse one has only three points to a wavelength in the double slit, so a slow device
  shows fewer frames and not a worse wave.

A backend that is not there leaves the work to JavaScript. `view.using` says what is at work: `{ backend, grid, why }`, with the reason in `why`.
The quantum fluid also hands a loop with a camera and a warm cloud from the card to Rust. In Rust it gives JavaScript's numbers to the last bit, but
for the warm cloud, because its passes do the same sums in the same order. For the photon pairs the camera's picture is the slow part. Rust makes it about
three times as fast and a card faster still, and the other pictures are JavaScript's, whatever is picked.

**A seed** has to give the same run on every device, so a view that is mounted with one, or reset to one, takes `auto` as JavaScript and the usual grid. The
advanced part copies the backend and the grid that show, along with the seed. Films, held times and tables of numbers go by those too. Between
JavaScript and a card a dot of the double slit can fall one step sooner or later, and a rare one elsewhere.

## Staying at a time

```js
view.probe(0.4);          // from now on it shows t = 0.4 of this run, whatever is set
view.set({ height: 9 });  // worked out anew from the start, and shown once it has got there
view.probe(null);         // lets go, as view.play() does
```

It keeps to the same seed, so that only the setting makes a difference. While a run is on its way, the picture stays as it is, and
`view.progress` says how far it has come. Where a clock counts passes or periods whose length depends on the settings, the time itself is
what stays, so a faster packet will have come further: `view.probe(1.5, { real: true })` takes it in the unit of `demo.clock.real`. The
site has this as a row under the settings, except for games that a hand plays, where a time means nothing once a setting has changed.

## Pictures and films

```js
const png = await view.picture({ width: 1920, height: 1080 });                    // a Blob
const { blob, name } = await view.film({ seconds: 8, fps: 30, theme: "light" });
const tape = await view.record();                                                // what a hand does from now on
const { blob: taken } = await tape.stop();
```

All of it is made in the page, and nothing is sent anywhere. `view.film()` works the run out again from its settings and its seed, frame by
frame, so none is dropped however slow the lab or large the picture. `film("bell", { … })` does the same with no view on the page.

| Option | |
|---|---|
| `as` | `"film"`; `"frames"`, a ZIP file with a PNG picture for each frame, a table of the numbers and the settings; or `"numbers"`, the table alone, which also works without a page |
| `from`, `to`, or `from`, `seconds` | the stretch of the run, in its own unit, or how long the film lasts. Left out, it is the whole run, or ten seconds of one that has no end |
| `fps`, `speed` | frames a second, and how fast it plays against its usual pace |
| `width`, `height`, `points` | the size in pixels, up to 4096 a side, and how many points wide it is laid out: fewer make its words larger |
| `params`, `seed`, `theme`, `picture`, `yaw`, `pitch`, `above` | as for `mount()`. A view fills in its own |
| `progress`, `signal` | a function that is told the share that is done, and an `AbortSignal` |

A film is an MP4 file. Which format is in it depends on what the browser can make:

| | |
|---|---|
| Chrome 94, Safari 16.4 and later, Firefox 130 and later on a computer | H.264, which plays everywhere, where the system has an encoder for it, and otherwise VP9, which plays in browsers and VLC |
| Firefox on Android, and older browsers | recorded in real time by `MediaRecorder`: MP4 in Safari, WebM elsewhere |
| none of these | no film, but its frames |

A recording has the size of the picture on the screen, as it is on medium, and leaves out buttons, the pointer and sound. A film from the settings leaves out what
was done by hand, which `view.worked` tells.

## Without a page

```js
import { run, still } from "./demos/index.js";

const test = run("bell", { quality: 90 }, { seed: 1 });
test.seek(5000);                       // the Bell test's clock counts pairs
test.readings.S;                       // 2.5 or so

still("bell", { time: 5000, width: 480, height: 280 });   // SVG text, on the light theme
```

A still is drawn by the same code as the live picture. The 3D ones are worked out without a graphics card, in a second or two.

## On a TeXCast slide

[In your own page or slides](embed.md#on-a-texcast-slide) starts from nothing, with a whole deck. This is the list.

Copy or point to `dist/qmkit-demos.js`. Each lab is a component called `qmkit-<name>`:

```latex
\Component[in=figure,align=center,script=qmkit-demos.js,width=88,height=56,
  params={shape=double,energy=3,time=0.15},
  at={2}{time=0.45,duration=5},
  at={3}{time=0.8,duration=5}]{qmkit-tunnelling}
```

`params` takes the lab's settings and, for every lab:

| | |
|---|---|
| `time` | stand at this time, and move with the steps. Left out, the lab plays by itself, and the PDF shows a typical moment |
| `play=off` | hold still without a `time` |
| `theme` | `light` (default), which TeXCast's dark mode turns over with the slide, or `dark` |
| `yaw`, `pitch`, `above`, `closer` | in degrees, 0 to 1, and 1 to 6. They move between steps too |
| `picture`, `seed` | as above |
| `sound` | `on` for a lab with sound. Slides are silent without it |
| `points` | points to the millimetre, 4.4 by default. Fewer makes the words larger |
| `look=deck` | the lab is part of the slide: see below. `own`, the default, is the lab as its page has it |
| `paper`, `ink` | with `look=deck`, the deck's background and its words, as six hex digits. White and near black by default |

### As part of the slide

Without `look=deck` a lab on a slide is a small page in a frame. With it:

- LaTeX sets the lab's words, in the deck's own type, with `\Label`. They stay on what they name as the picture moves.
- The lab takes the deck's colours. In TeXCast's dark mode it shows its own dark version, where it would otherwise be a negative.
- What can be dragged on the lab's page can be dragged on the slide, such as a detector's arm. The deck's sliders follow, and the next step takes it back.
- A slider that the page draws into the picture is left out, because the deck has `\Control`.

Some labs come with a slide that has all of it: Bloch sphere, Bell test and A cat state fading. **Copy its ready TeXCast slide**, under Advanced on the lab's page, gives the LaTeX. This writes the same as a deck of one slide, with a
script that holds that lab alone, a sixth of the size of `qmkit-demos.js`:

```sh
node tools/bundle.mjs --slide bloch talk/        # talk/bloch.tex and talk/qmkit-bloch.js
path/to/texcast/tools/texcast -m slides -H talk/bloch.tex
```

A setting that starts the simulation again is better switched than moved: `types={height=switch}`. The PDF needs no Chrome.
[`examples/texcast/qmkit-slides.tex`](../examples/texcast/qmkit-slides.tex) is a deck that steps through a time, changes a setting, turns the view,
and has a slider. TeXCast's own tool builds it, as a PDF and as a page:

```sh
path/to/texcast/tools/texcast -m slides -H examples/texcast/qmkit-slides.tex
```

[`examples/texcast/revolutions/`](../examples/texcast/revolutions/README.md) goes further: a component of its own that calls the library and the physics of several labs, and a deck that TeXCast turns into the film on the front page.

## Writing a lab

A file in `demos/`, called by the lab's name, that ends in `export default define({ … })`, and a line for it in each list in `demos/all.js`. Its card in the grid and its
page, with its picture, controls, figures and notes, are made from that: no page is edited by hand. Then record its thumbnail with
`node tools/thumbs.mjs --with /tmp/thumbs <name>` (the top of that file says what it needs) and put
the two files it writes on the branch `assets-only`, as below. Until then the grid shows a still, and `tools/check_all.sh` fails. Its title, area, level, tags and related labs go under `labs` in
`kit.json`, from which its place in the grid and its related labs come. The [page of all kits](https://tonyxtyan.github.io/PhysicsKits/) takes them from there too, with the thumbnail,
once a night, or at once with **Run workflow** under Actions, Pages, in [PhysicsKits](https://github.com/TonyXTYan/PhysicsKits). A line in `tools/guides.mjs` says which part of this documentation its page links to. The checks of its physics go in `tests/js/demos/<name>.test.mjs`, where they are
found without a line anywhere else, and a second file of its own, if it needs one, in `demos/parts/`. `demos/bell.js` is the pattern for a picture drawn in 2D, and
`demos/tunnelling.js` for a surface in 3D.

The thumbnails are on the branch [`assets-only`](https://github.com/TonyXTYan/QMKit/tree/assets-only), which has a root of its own, so that
`main` stays small. `assets-only.lock` holds the id of one commit there, and `tools/media.mjs` brings the files of that commit to `demos/thumbs/`
and `xr/thumbs/`, and the live version of the front page's film to `films/`, all of which Git ignores. The builds and tests run it by themselves. To add a thumbnail, or a new one for an old lab:

```sh
git fetch origin assets-only
git worktree add -B assets-only ../qmkit-assets origin/assets-only
cp demos/thumbs/<name>.{mp4,webp} ../qmkit-assets/demos/thumbs/
git -C ../qmkit-assets add demos && git -C ../qmkit-assets commit -m "Thumbnail of <name>"
git -C ../qmkit-assets push origin assets-only
git -C ../qmkit-assets rev-parse HEAD > assets-only.lock
```

Then commit the lock with the lab. Only ever add commits to `assets-only`: older versions of the site still need theirs.

| Part | |
|---|---|
| `name`, `title` | `name` is its address, `lab/<name>/`, and its TeXCast component, so it stays once it is public. `tab` is a shorter title, for places with little room |
| `line` | what it shows, in one sentence of at most 90 letters, for its card |
| `kind` | the part of the grid that it goes in: `"educational"`, which it is by itself, `"games"`, `"research"` or `"utilities"`. A part shows once it has a lab. `KINDS` in `kit/define.js` has their headings |
| `model` | for a lab of the kind `"research"`: which model it solves and what that leaves out, in a sentence or two, for its card and its page. Such a lab is on a question from the research literature that has no ready formula, in real units, and among its `notes` are "Checks" and "Where it stops being right" |
| `thumb` | what its thumbnail shows, if not the first stretch of the clock: `from`, `to`, `log`, `params`, `seconds`, `hold`, `fade`, `width`, as `tools/thumbs.mjs` has them. One that is put together out of several scenes has a file in `tools/thumbs/`, as `standard-model` does |
| `params` | `range(label, [min, max, step], value, more)` and `choice(label, [[value, words], …], value, more)`. For a tool, `more` can have `exact: true` for a value that can be typed, with its `unit`; `log: true` for a slider that goes by ratios; `whole: true` for a count, which is rounded, or for a choice of numbers with nothing between them; `when(params)`, false while a setting does not apply and has no control; `off(params)`, the same the other way round, for one that is there and means nothing just now; and `fixed(params)`, true while it counts but is given, so that its value stands without a slider. A slider that goes by whole numbers gets a button for one down and one for one up by itself. `demos/bragg.js` is the pattern. Where one setting narrows another, `limits(params)` gives the least and most it can be now, and a choice can have `brings(value)`, other settings that start anew with each pick: `demos/topological-conveyor.js` has both, for its assignments. `several(label, [[value, words], …], "a+b", more)` is for any number out of a few, as boxes to tick: its value is their names with `+` between them, or `none`, and `chosen(value)` gives the list. `letters(label, [[letter, words], …], "auto", more)` is one of a few for each of several things whose number a run decides, as the spins of a diagram that somebody draws: `places(params, frame)` says what there is, and `demos/standard-model.js` has it. A choice with `preview(c, w, h, value, theme)` shows each of its options as a small picture that this draws, and one with `chapters`, `{ heading: [value, …] }`, puts those under a heading in a list that opens. `advanced: true` moves a setting to the advanced part, where `note` can say in a sentence what it does; `onGrid(work)` gives the two that a wave on a grid has, how fine it is and how long its steps are. A setting's name, and the values of a choice, stay once they are public, because frames and slides elsewhere use them: `node tests/docs/embed.test.mjs --write` notes new ones, and the test fails if one goes. The names in the table above are taken |
| `groups` | `[[name, words], …]` for a lab with many settings. Each setting names its `group`, and the panel shows one group at a time, behind tabs |
| `compact` | `true` for a short panel: choices with many words and the presets become lists that open, the choice named by `modes` stands only on the picture, and the buttons on the picture keep to one row each, also on a phone. `demos/standard-model.js` and `demos/universe.js` have it |
| `oneRow` | `true` for buttons on the picture that keep to one row each, also on a phone, as those of a `compact` lab do. `demos/symmetry.js` has it, whose choice named by `modes` has seven names |
| `former` | names that settings no longer go by, for the links that still use them: `{ old: (value, params) => ({ name: value now }) }`, or for a choice `{ old: { value: { name: value now }, … } }`, as in `demos/path-integral.js` |
| `clock` | `unit`; `pace(params, run)`, units a second; `step`, for one press of a step key; if it ends, `end` and the `rest` in seconds before it starts over; and for slow ones, `most`, the longest stretch to work out between two frames (with `whole`, whole units go at once and `most` is for the rest). `real: { unit, per(params, run) }` says how much time one unit is where the settings change that, `quick` has the settings for a first look while a slider moves, such as a coarse grid, and `hold: false` keeps a lab from offering to stay at a time |
| `simulate(params, { random, gpu, rows, by })` | returns the simulation. `gpu` is a GPUDevice when the graphics card is to do it, and `ready` in the simulation then a promise of what has been asked for. `by` is the backend's name, and `rows` the passes of `js/fluid.js` in Rust, where they can be had, with `rows.open()` for that module's other sums. A simulation that goes to any time at once gives the promise as `pending` instead, which begins what the next frame needs when it is asked for. Settings that the card is no good for are told by `instead`, `{ backend, why }` |
| `backends` | what can work it out: `["js", "rust"]`, if left out. `auto` starts with the first. `["js"]` for one that does without the library and has no Rust of its own, and `"webgpu"` besides for one whose simulation takes `gpu` |
| `easy` | `true` where a graphics card can do the physics but there is so little of it that bringing the numbers back costs more: `auto` then goes by JavaScript and Rust alone, and the card is for who picks it, as in `demos/quantum-field.js` |
| `pictures` | `stage`, and `chart` if there is one |
| `tell(frame, params)` | the words that change: `story`, `figure: [value, text]`, `bar`, `key`, `rows: [[name, text], …]` |
| `readings(frame, params)` | the same as numbers, for other code |
| `still`, `print` | the time to show when it does not play, and in a PDF if another suits that better |
| `words`, `notes` | paragraphs, `STORY` among them for `tell().story`; and `[title, text]` pairs, with `"page/#heading"` in the documentation as a third where that says more. The notes are on the page that explains the lab, `lab/<name>/explained/`, which is made of what the lab declares: each goes to the physics, the method or the limits by its title, as `tools/pages/explained.mjs` says |
| `leavesOut` | what the lab leaves out, in two or three sentences, for the same page. Only a lab with a note on that, such as "Where it stops", needs none |
| `slide` | the slide that it comes with, as the top of `slideOf` in `demos/kit/deck.js` explains: how LaTeX writes each of the picture's words, the steps with what each says, and the controls. The picture writes such a word with `word(c, name, text, x, y)` of `demos/kit/words.js` in place of `c.fillText(text, x, y)`, so its page and its slide have it in the same place. `state.slide` is true while it is drawn for one. `tests/slides.mjs` plays every such slide in two browsers, and has a line for each lab on which a hand does something else than turn the picture |
| `units` | the units that its numbers can be shown in: one of those in `demos/parts/units.js`, such as `ANY` for a lab with $\hbar = m = 1$, `LATTICE` or `TRAP`, or as `demos/kit/units.js` explains. Each `range` that has a unit then says `of` which quantity it is, `"length"`, `"time"`, `"energy"` or another that its units have, `clock.real` too, and `tell(frame, params, say)` writes a figure as `say(value, "length", digits)`, or as `say(value, "length", text)` with a text for the lab's own units. A slider that moves something else, such as half of a distance, has `is(value, params)` for what it comes to. The `text` of a `range` stays the one in the lab's own units |
| `calculation` | `[[words, settings, says], …]` for a lab whose exactness is a matter of work: a row of buttons, each of which stands for a few of its advanced settings. `says` is a sentence on what that costs and how far off it is, or a function of `view.using` for one that the device decides. `demos/parts/slits.js` and `demos/tunnelling.js` have it |
| `presets`, `buttons`, `again` | `{ words: settings }`; `[{ label, act }]` or `[{ label, hold, release }]`; what "Start again" says and does. `chapters` puts some of the presets under a heading, as for a choice. A button may also `set` (settings => settings), `play`, be `main`, and be `off` or shown only `when`. One with `press(view)` does all by itself and gives words on it, which show for a moment. It may have a `key`, and `why(frame, params)`, which says in words why it can do nothing now, or null. `demos/quantum-measurement.js` has one |
| `byHand` | what a hand has made in the lab, such as a drawing, for "Save the setup": `of(frame, params)` gives it as plain data or null, `fits(data)` says whether data from a file is one, and `act` is what the simulation is told with it. `unlinked(params)` says in words why a link cannot hold it |
| `modes` | the name of a choice that says what a press on the picture does. It becomes a row of buttons along the top, with its label before them as the question that they answer. With many of them, `shelves`, `{ words: [value, …] }`, puts them in a few groups, of which one is open. Names and addresses stay as they are |
| `scrub`, `bare`, `shape`, `heavy` | a slider for the time, whose value reads as `text(t, params, say)`; no buttons on the picture; a stage that is `"tall"`, `"full"` for one that takes as much of a phone as it can, or `"desk"` for one with several pictures and its settings in `groups`. On the site they differ only in how much of a narrow screen the picture keeps while the settings scroll under it; run it in a worker |
| `limit` | for the few labs that an old computer may be too weak for: how many milliseconds there may be between two new frames. Where they take longer, the lab stops, says so and offers to go on anyway |
| `sound` | what is heard, and what it stands for: see below |
| `tools(view, element)` | for a lab that is worked in: puts controls of its own, which settings and buttons cannot be, into an element under its settings. Only the site calls it, so this is also the place for what a browser should remember: `demos/periodic.js` keeps its records there |

A picture is `canvas(draw, more)` for 2D, `surface(scene, more)` for a landscape or `cloud(scene, slice, more)` for a fog, from
`kit/pictures.js`. `more` can have `label` (for screen readers), `home(aspect)` (where a 3D one is seen from), `spin` (radians a
second while it plays), `dense` (the most pixels to a point on the level medium), `touch(x, y, state)` (the time a press on the picture stands for, along which a finger can also drag sideways), `hint` (what a hand can do on it, in a sentence of at most 80 letters or as a function of the settings, null where the picture says it itself), `numbers` (true where numbers in the lab's own units are written into it: it then says so while somebody has picked others) and, for a `canvas`, `forget(keep)` (gives back
what the picture has kept in `state.keep` on a graphics card).
A `surface` with `part: true` shows a height of which only a share has a phase: `demos/condensate.js` is the pattern. A ball in a 2D picture,
with its circles, letters, arrow and skin, is `Globe` in `kit/globe.js`.

`demos/parts/phase-space.js` draws any density matrix `{ n, re, im }` over phase space, whatever made it: `PlaneMap` for an oscillator's in number
states, as a field for a `surface`, and `SpinMap` with `paint` for a spin's, on a `Globe`. A `SpinMap` can be any picture
from Husimi's to the P function: `new SpinMap(n, { s, ...finely(n) })`, as in `demos/squeezing.js`. The file also has the states to start from. `demos/parts/decay.js`
fades such a matrix under loss, warmth, phase noise and random turns, at any time at once: `demos/cat.js` and `demos/qubit-decoherence.js` are
made of the two. `demos/parts/qubit-noise.js` takes all states of a qubit at once through noise, as a matrix and a shift of the Bloch vector, or many single qubits that stay pure, and `demos/parts/ball-image.js`
draws such an image of the ball in a `Globe`: [their page](decoherence.md) derives it, and `demos/decoherence.js` shows it. `demos/jaynes-cummings.js` has both maps in one picture, of an atom and light that share a state. `demos/parts/quantum-field.js` takes a free field to any time at once, along a line or round a poke on a sheet, and draws its vacuum by lot; `demos/parts/field-view.js` shows either
as balls on springs: [their page](quantum-field.md) derives it.

A picture that is played with has a `hand`: `down`, `move`, `up`, `cancel`, `over`, `leave`, `key` and `lift`, each called with a point (or a key's
name), the state and the view. They call `view.act(…)` or `view.set(…)`, and keep what is only half done in `state.keep`, where the
drawing finds it. Where `key` takes the space bar or one of the letters P, R, S and F, which the page has for every lab, `keys` beside it says in words what they do there, `{ " ": "Putt" }`, for the list of keys
in the panel. `demos/sandbox.js` is the pattern on a canvas, and `demos/bowling.js` on a surface, where `state.floor(x, y)` is the place on
the floor under the pointer. In a picture that is also turned by hand, `down` returns false where there is nothing to take hold of, and the drag
turns the view: `demos/stern-gerlach.js` is the pattern, whose magnets turn, and `demos/parts/start-ring.js` has the ring that turns an arrow in a ball, as in `demos/decoherence.js`. It draws what can be held only if `state.hands` is true, so a slide
and a still show none of it. A finger scrolls the page unless `down` took hold of something. Where `down` returns `"loose"`, a press counts, but
the finger may still go on to scroll, as before a game of `demos/periodic.js`. Where a press anywhere sets something, as on a map, wrap the hand in `gentle` of `demos/kit/gentle.js`:
then a tap and a stroke sideways do it, and a finger that scrolls past sets nothing. `demos/collapse.js` is the pattern, and `tests/js/touch.test.mjs` tries a finger on every lab. Two fingers are the kit's own: they turn and tip any picture with a `home`, and bring a `surface` or a `cloud` closer, as Ctrl with the wheel, a trackpad and + and − do. While a finger sets sliders on the picture, their values
stand beside it. Leave room for the buttons: `state.head` at the top and `state.room` at the bottom, which are as much as the rows really take. A lab that waits
for a hand should do something by itself until there is one, for its thumbnail, a slide and a still.
`demos/parts/table.js` is the 2D table they run on: changing ground, waves thrown in, and measurements. `demos/kit/field.js` draws it.
`demos/parts/shapes.js` turns outlines drawn by hand into boxes, with their states, walls and nodes. `demos/parts/billiard.js` finds the states of a box with two mirror lines far higher up, 500 of
them in about a second, as sums of plane waves and without a grid: `demos/scars.js` is made of them. `demos/kit/sound.js` strikes notes and holds
chords whose parts change, once a press has allowed it: `demos/eigenstates.js` shows how a picture is wrapped to be heard.
`demos/parts/ladder.js` flies a cloud of helium through any list of Bragg pulses and gives its share in each momentum state, the fringe of the
last pulse, and its picture in space and time. `demos/interferometer.js` is the puzzle made of it.
`demos/parts/atoms.js` works out the levels and clouds of whole atoms, one electron after the other, and `demos/parts/elements.js` has what is measured of
them. `demos/periodic.js` is the game made of both.
`demos/parts/collapse.js` has how fast a ball in two places loses its fringes to a collapse or to gas, and what experiments leave of the collapse: [its page](collapse.md) derives both. `demos/collapse.js` is
made of it, and is also the pattern for dots that keep their luck, so that they move when a setting does.
`demos/feedback-cooling.js` follows a state that is watched, as a hill by formula or as a density matrix, and `demos/calm-condensate.js` a wave on a grid with a camera and a loop beside it.
`demos/parts/meter.js` has light that reads two wells of atoms, by four couplings, without a cutoff in photon number, and `demos/parts/meter-run.js` such pulses one by one or as a current beside its continuous limit: [their page](measurement.md) derives both. `demos/quantum-measurement.js`, made of them, is the pattern for a run that goes over the same chances again when a setting changes. `demos/parts/spin-wigner.js` gives the Wigner function of a hundred spins in milliseconds, and `demos/parts/meter-axes.js` draws plots with LaTeX's letters. `demos/parts/telling.js` says how many bits a pulse tells on average and which one tells the most. `demos/parts/meter-guide.js` has guided walkthroughs that point at controls and at parts of the picture, and is the pattern for them.
`demos/quantum-fluid.js` has a flat condensate with vortices, whose physics is in `js/fluid.js`: [its page](quantum-fluid.md) says what that can do. It is the pattern for `groups` and `"desk"`.
`demos/parts/epr.js` has the pairs of Einstein, Podolsky and Rosen, how sharply a reading on one tells of the other, and values that both could have had from the start: [its page](epr.md) derives them, and `demos/epr.js` shows them.
`demos/parts/polarisers.js` has light through filters and wave plates in a row, as four numbers that serve a bright beam and single photons alike: [its page](polarisers.md) derives them, and `demos/polarisers.js` shows them. It is also the pattern for a picture with two things that a hand turns each by itself.
`js/crystals.js`, a module of its own, has what nonlinear crystals do with light, `demos/parts/spdc.js` what a camera and two detectors see of their pairs, and `demos/spdc.js` shows it: [its page](spdc.md) derives both.
`demos/parts/gravity.js` has two masses that pull at each other while each is in two places, and what gas and the Casimir force do to them: [its page](gravity-entanglement.md) derives it.
`demos/gravity-entanglement.js`, made of it, is the pattern for `modes` that change the whole picture, with a point to drag in the second.
`demos/kit/axes.js` draws the axes, the ticks and the legend of a chart in a picture, and `demos/kit/maps.js` has colours for a density: grey, Lipari and Heat.
`demos/parts/isotopes.js` has twelve atoms with their masses and, for ten pairs of them, the published scattering lengths, `demos/parts/mixture.js` has two gases in one trap that push or pull each other, `demos/parts/fillings.js` has a few bosons or fermions on the levels of a trap, exactly, and `demos/fermi-sea.js`, made of the three, is the pattern.

`demos/parts/slit-paths.js` has the wave behind two soft slits and the paths that the pilot wave gives a particle in it, `demos/parts/bets.js` has agents who learn the phase between the slits from the dots, `demos/parts/branches.js` has the weights of the branches of many worlds, and `demos/interpretations.js`, made of the three, is the pattern for
several pictures of one run side by side: [its page](interpretations.md) says how each is meant.
`demos/parts/harper.js` has the bands, the gaps and the edge states of a square lattice in a magnetic field, and `demos/hofstadter.js`, made of it, a wave on such a lattice with sites that a hand cuts out: [its page](hofstadter.md) derives both.
`demos/parts/perturbed.js` has a system with known states and a change that is turned up, exactly and in any order of the series, and `demos/perturbation.js`, made of it, charts of both with a change that a hand draws: [its page](perturbation.md) derives them. `demos/parts/perturbed-equations.js` writes its equations with their numbers.
`demos/parts/pool.js` has balls that are Gaussian waves, cut into thin beams where they meet, in all the branches of a shot at once: [its page](quantum-pool.md) says how good that is, and `demos/pool.js` is the game.
`demos/parts/mot.js` has atoms as points that single photons kick about, in six beams of light and a field, and `demos/parts/mot-rounds.js` the rounds that are played with them: [their page](laser-cooling.md) derives the push, and `demos/cooling-arcade.js` is the game.
`demos/parts/gate-rules.js` has nine spins under gates and measurements as a stabiliser state, exactly and in 27 small numbers, with the rules of a game and three players: [its page](gate-noughts.md) derives them, and `demos/gate-noughts.js` is the game. `demos/parts/spin-ball.js` draws one spin's ball, small, with an arrow that looks different along each of the six axes and with the names of the states.
`demos/parts/laser.js` has diodes, gain chips and laser crystals with what stands around them, and two amplifiers: [its page](laser.md) derives them. `demos/parts/pulses.js` has the pulses of such lasers and the comb, and `demos/parts/doubling.js` a crystal behind them that doubles the light. `demos/parts/amplify.js` sends pulses of a few photons through pumped atoms, for `demos/laser-amplifier.js`, and works out the chance of each number that can come out: [its page](laser-amplifier.md) has the formulas. `demos/parts/lasing.js` plays stimulated emission atom by atom. `demos/laser.js` is the bench, and `demos/parts/laser-view.js` the pattern for a tray of parts to drag onto a picture.
`demos/parts/path-sums.js` adds up the paths of a particle in four ways, with their arrows or, in imaginary time, their weights: `demos/path-integral.js` shows them.
`demos/parts/feynman.js` finds all tree diagrams of a reaction in the Standard Model and works out what each gives, and `demos/parts/diagram-picture.js` draws them: [their page](standard-model.md) has the rules. `demos/standard-model.js`, made of both, is
the pattern for building something by hand on a board, with every step to take back. `demos/parts/loops.js` finds and counts all diagrams of the electron's magnetism with a number of loops.
`demos/parts/spectra.js` has the lines of nine elements from NIST, and says which of them a star of any temperature shows and how strongly.
`demos/starlight.js` is the game made of it.
`demos/parts/universe.js` turns a list of forces and fields into what `demos/universe.js` shows, with [`js/gauge.js`](gauge.md) behind it, and `demos/parts/universe-tools.js` is the pattern for `tools` with rows of controls that come and go: [its page](universe.md). `demos/parts/universe-dark.js` has the ideas for dark matter and for gravity as data, `demos/parts/universe-groups.js` draws all simple groups with their Dynkin diagrams, and
`demos/parts/clumping.js` lets matter fall together on a mesh in a universe that grows: each of the three can be used by itself. `demos/parts/galaxy.js` says how fast stars orbit under six theories of gravity and six kinds of dark matter, in five measured galaxies, and `demos/parts/galaxy-run.js` and `galaxy-view.js` let one turn on any canvas: [their page](galaxy.md) has the formulas.
`demos/density-matrix.js` has what can be done to a small density matrix by hand: the room that an entry has while the others stay, the nearest
matrix with an entry of one's own, and the entanglement of a mixture. `demos/number-states.js` has the chances of each number of photons, and
what an atom's answer, a photon more or fewer, and a leak make of them.

**Sound** has to tell something: a counter's tick for each pair, or a pitch for a place. A lab in which nothing happens at any one moment is
better silent. `sound` holds

- `says`: what the notes stand for, for people. It goes among the lab's `notes` as "What you hear"
- `hear(now, was)`: the notes for what has happened between two frames, each given as `{ frame, params, t }`. It looks at nothing else, so a
  seed gives the same notes every time. It is not called for a time that was gone to, nor after a new start
- `needed: true` if the lab is poor without it. On the site such a lab starts with its sound on, and a few words say so. All others start
  silent. In other people's pages and on slides every lab is silent until it is asked
- `setting`: for a lab that sees to its sound itself, as `demos/eigenstates.js` does, the name of its choice between `"on"` and `"off"`.
  It then has no `hear`, and no loudspeaker but its own

A note is `{ body, pitch, to, seconds, loud, side, t, after }`: `"tone"`, `"tick"` or `"knock"`; hertz, and `to` if it glides; how long it takes to
die away; 0.2 for an ordinary loudness; −1 for left to 1 for right; when it came, on the lab's clock; and seconds to wait after that. Only `pitch`
is needed. `demos/kit/effects.js` makes the samples from sines, `mix()` there puts notes together without a page, and
`demos/bell.js` is the pattern. `tests/js/sound.test.mjs` checks every lab's notes.

**What a page loads.** On the site a page loads its own lab and no other: `demos/open.js` finds the file by the lab's name, and so does
the worker. `tools/ahead.mjs` names all the scripts in the head of the page, so that they come at once. What few visits need is fetched when it is
asked for: what makes films, the library in Rust, and what writes files for other programs in the Standard Model lab. So keep out of a lab's file whatever would bring another lab along. What two of them
share goes in a file that is neither, as `demos/parts/slits.js` and `demos/parts/table.js` do. `mount("tunnelling")` from `demos/index.js`, and `dist/qmkit-demos.js`, still have every
lab. `node tests/js/gallery.test.mjs` fails if a page grows past 320 KB of compressed scripts.

**The simulation** is any object with `t`, `advance(by)` and `frame()`. `frame()` returns plain data, which is all that pictures and
`tell` ever see. It may also have

- `set(params, changed)`, which returns true if it took the change without starting again. Without it, any change starts it again
- `seek(t)`, if it can go to any time at once
- `end`, if that depends on the settings
- methods of its own, for `act`
- `ready`, a promise of its start, and an `advance` that returns a promise, if the graphics card does the work. `destroy()` then frees it

**Rules that keep a lab usable elsewhere**

- The library comes from `kit/qm.js`, `import { qm } from "./kit/qm.js"`, and never straight from `js/qmkit.js`, because what stands behind it
  changes with the backend. Call it from the simulation, and not at the top of the file.
- Chance comes from `random` only, never `Math.random`. Let what happens depend on the time reached and not on how many calls it
  took: count in the clock's own unit, as the Bell test fires `floor(t)` pairs.
- A picture is a function of its state: `draw(c, { frame, params, t, w, h, theme, keep, still })`. No clocks, no elements, no globals.
  What moves by itself is worked out from `t`. `keep` is an empty object of the picture's own, for what is costly to make twice.
  `room` is the height that buttons take at the bottom, and `ratio` how many pixels a point has.
- A heavy lab's `frame()` may list arrays it made for that frame alone as `spare`. They are then handed over, not copied.
- Colours come from `theme` (`ink`, `soft`, `strong`, `rule`, …) or, for a phase, `phaseColour`. Never `#fff`. Pixels start from
  `theme.ground`, the paper in linear light. Ask for `theme.light` and never for a style by its name. See [The look](#the-look).
- Lay out in `w` and `h`, which are points. On a slide they are often around 440 by 260.
- `c` may be the SVG recorder in `kit/draw.js`, which has the usual calls. For a picture made of pixels, use `pixels()` there.
- Drawing takes the time, more than the physics of most labs. What seldom changes goes in a `layer()` of `kit/draw.js`, which is painted once for a key and then copied. Many small things that look alike go in `stamps()`. A long line through many points is cheap, and many short ones are not: `polylines()` draws them as one.
- Nothing at the top of a file may touch the page, because the file is also loaded in Node and in a worker.

`node tests/js/kit.test.mjs` checks these for every lab in `demos/all.js`. `node tests/js/sliders.test.mjs <name>` moves every control to both of
its ends, and fails if a number is lost on the way or if a setting changes nothing that can be seen. `node tools/bundle.mjs` writes `dist/` again, and
`tools/check_all.sh` fails if that was forgotten.

## The look

`demos/kit/style.js` is the one place for the colours and fonts of the labs, their pages, this documentation and the boards in a
headset. Each style is one entry there, and there are four: `dark`, `light`, and both with more contrast. To add one:

1. Copy the nearer of the two entries, give it a name of its own, and change its colours, each written as `#rrggbb`. The paper can have
   any colour. Whether a style counts as light follows from that, and with it how strongly phases show. The comments say what each colour
   is for, and which can be left out.
2. Run `node tools/bundle.mjs`, then `node tests/js/style.test.mjs`. It draws every lab in black, white and two other papers, and fails if a
   file elsewhere has a colour of its own.
3. Build the site and look. `mount()` and
   `?theme=` take the new name, and saved pictures and films offer it as a background.

A page elsewhere needs no change here for a style of its own:

```js
import { draw } from "./demos/index.js";

const cream = { ...draw.themes.light, paper: "#f6efe0" };
const warm = mount(element, "double-slit", { theme: cream });
```

Where a colour stands for something in the physics, a lab takes it from one of these, so that the same thing looks the same in all of them:

| What it stands for | Where it is |
|---|---|
| the phase of a wave | `phaseColour` in `kit/colour.js`, with two wheels |
| two or three things that have to be told apart | `apart` in a style |
| kinds of particles, and forces | `matter` and `carriers` in a style |
| the three charges of the strong force | `colours` in a style |
| how much there is of something, in three steps | `steps` in a style |
| how much, at every place of a map | `mapOf` in `kit/maps.js`: grey, Lipari or Heat |
| light of one wavelength, and what glows at a temperature | `light` and `glowing` in `kit/light.js` |
| light whose pitch has gone up or down on its way, and how fast a clock runs against another | `shift` and `rated` in `kit/shift.js`, for SRKit and GRKit |

The hues of `apart`, of `colours`, and of `matter` with `carriers` are different colours to the colour-blind too, which `tests/js/style.test.mjs` works out for the three
common kinds. Change one and it says which two have come too close. The first wheel of phases is the only one here that they can't read all the way round.

What stays as it is in every style:

- **Phase:** hue is always the phase of $\psi$, in `kit/colour.js`. A reader can choose a second wheel there, whose phases the colour-blind can tell apart: `turnTo("safe")` takes it, or `data-wheel="safe"` on `<html>` when the page loads. A table of phase colours goes through `tabled`, which fills it again for another wheel. Quantum Courier and the Fermi sea have hues that are none, `apart` in a style, and say so. The Standard Model lab and Build your own universe have colour schemes from `matter`, `carriers` and `steps`, which are off to begin with, and say so too. The orders in the perturbation theory lab have the three of `apart`, and it says so. So do the curves in the charts of the quantum measurement lab.
- **Light itself:** the spectra in Name that star and the camera pictures in Ghost imaging are black where there is no light.
- **A photograph:** Schrödinger's portrait in Fourier flight, and the maps beside it, stay dark on a light page, where they would be a negative.
- **The headset:** the scenes are dark, because what they draw glows.
- **The grid:** its moving pictures are recordings on black.
- **Frames:** a page under `embed/` starts by `?theme=` alone, whatever a reader has picked on the site, and is dark without it. The circle under its picture, `kit/switches.js`, changes that for the visit.

The site remembers what a reader picks, in that browser, and is dark until then. `tools/look.mjs` has that, and puts the colours in
front of the pages' style sheets.

## Light that is brighter than white

Many screens can show more light than the white of a page. On those the beams in [the laser lab](https://tonyxtyan.github.io/QMKit/lab/laser/) are brighter than that, on a dark page, and the menu behind the circle has a row HDR to switch it off. Where there is no such light the row says why. Words and controls never are brighter. [The benchmark page](https://tonyxtyan.github.io/QMKit/lab/gpu/#of-light) has a strip from black to eight times white, to see how far a screen goes.

A 2D canvas ends at white. So `demos/kit/glow.js` puts a second canvas over the picture, on WebGPU, which shows the finished picture once more where something glows, up to about four and a half times as bright. A lab asks for it with `glow: true` in
its picture, and draws what glows a second time on `state.glow`, a 2D context of its own. How opaque that is says how much brighter the picture gets there. For `canvas(glowing, { glow: true })`:

```js
const glowing = (c, state) => {
  beam(c, state);
  if (state.glow) beam(state.glow, state); // null where the screen or the browser can't, on a light page, for a still, or switched off
};
```

Films, saved pictures and frames in a slide's PDF stay as they are. Only what gives light should glow, or the eye takes it for the most important thing in the picture.

## Without a network

A lab that was opened once on the site works again without a network, and a button at the bottom of the front page keeps all of them on the device, in about 10 MB. The site's service worker does it, `sw.js`, which `tools/pages.mjs` writes from
`tools/pages/worker.js`. A page is kept only once every style and script that it needs has arrived. With a network a page always comes from there, and a new version of the site replaces a kept lab whole or not at all.

The worker finds what a lab needs in its page and in its scripts. So write the address of a script or of another file in one piece, as in `new URL("./worker.js", import.meta.url)`, and not put together from parts. `tests/js/offline.test.mjs`
builds the site and fails where something is missing. The scenes for a headset, the recordings in the grid and frames on other pages are left out.

The same worker spares a second visit its downloads. The last step of `tools/build_site.sh` gives every picture, clip and font an address that changes only with the file, and the worker holds what was fetched by such an address, up to 64 MB. So after
a new build a visitor fetches the pages again, and of the rest only what has changed. A new thumbnail needs nothing for this. `tests/browsers.mjs` counts three visits in Chromium and in WebKit.

## In a headset

The scenes under "WebXR Experience" are apart from the labs, in `xr/`, because a room to stand in needs other pictures than a page does.
They share the physics. A scene opens in any headset whose browser has WebXR, such as Safari on Apple Vision Pro, and without one it is an
ordinary 3D view.

| | |
|---|---|
| `xr/sculptor.js` | a scene: what there is, as plain lists of clouds, lines, balls and boards, and what each hand can take hold of |
| `xr/mixture.js` | its physics, which draws nothing |
| `xr/condensate.js` | another scene, whose cloud is worked out anew for every picture |
| `xr/gas.js` | its gas: the Gross–Pitaevskii equation on the graphics card, and the same sums in JavaScript to test them by |
| `xr/threads.js` | finds the vortices in a block of $\psi$ |
| `xr/settings.js` | what the advanced part of a scene's page changes in the scene |
| `xr/bell.js` | a scene without clouds, whose pairs come from `BellRun` in `demos/parts/sim.js` like those of the lab |
| `xr/kit/room.js` | the canvas, the headset, eyes, hands and a mouse. The top of the file lists what a scene has to have |
| `xr/kit/fog.js` | works a wavefunction out into a block of values on the graphics card, once for both eyes, and looks through it |
| `xr/kit/pace.js` | draws the clouds with fewer pixels when a frame is late |

A new scene is a file like `xr/sculptor.js`, a line in `xr/all.js`, and a film for its card from `node tools/xr_film.mjs`. Its page and its
card are made from that. Rules for one:

- It never moves the viewer. It is put before them once, at the height of their eyes, and again only when they ask.
- Lengths are in metres. What matters lies within 30° of straight ahead, between 1 and 2 m away.
- On Vision Pro nobody knows where the eyes look until fingers meet, so nothing can light up under a gaze. Things to pinch are large and well
  apart, and `xr/kit/hands.js` forgives a gaze that is 4° off.
- It does not ask to track hands: the headset then goes on showing the viewer's own.
- It says what is computed and what is only drawn.

`node tests/js/xr.test.mjs` walks through every scene without a graphics card, and through a whole visit in a pretend headset.
`tests/js/headset.js`, that headset, also runs in a page, which then shows what both eyes see.
`tests/js/xr_gas.html` steps the gas on the graphics card and in JavaScript, and says how far apart the two end up. It needs a browser with
WebGL 2: serve the repository and open it.
