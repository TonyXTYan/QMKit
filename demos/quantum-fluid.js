// A flat box of rubidium that can be stirred, cooled and fed at chosen length scales, with its vortices followed and its energy sorted by scale while
// it runs. js/fluid.js does the physics, demos/parts/fluid-run.js what goes on in this demo, demos/parts/fluid-view.js its picture, and docs/quantum-fluid.md says how
// and what came of it. This file has its settings and its words.

import { rubidium } from "../js/fluid.js";
import { ANY, Stirred, densityFor } from "./parts/fluid-run.js";
import { chart, draw, hand } from "./parts/fluid-view.js";
import { STORY, choice, chosen, define, range, several } from "./kit/define.js";
import { count } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";

export { EVERY, Stirred, gridFor, startOf } from "./parts/fluid-run.js";
const micro = (v) => `${v < 9.95 ? v.toFixed(1) : Math.round(v)} µm`;
const cold = (v) => `${Math.abs(v) < 0.0005 ? "0" : Math.abs(v) < 0.0995 ? v.toFixed(3) : v.toFixed(2)} nK`.replace("-", "−");
const depths = (v) => `${v < 0.0995 ? v.toFixed(3) : v.toFixed(2)} μ`;
const cooling = (p) => p.loop === "all" || p.loop === "camera";
const beams = (p) => ["spoon", "comb", "paddles"].includes(p.stir);
const lit = (p) => ["lattice", "random", "tilt"].includes(p.stir);
const WITH_VORTICES = ["random", "pairs", "groups", "clusters", "same", "quench"];
/** How far a wall is from the other at most, in healing lengths, for the grid to be fine enough. */
const WIDEST = 540;

/** What every preset starts from, so that none keeps what the one before it had set. */
const PLAIN = {
  loop: "all", form: "even", rate: 120, finest: 2.8, coarsest: ANY, depth: 0.5, delay: 0, stir: "none", feed: 0, trap: "box", barrier: "none", start: "random", vortices: 48, shake: 0,
};

export default define({
  name: "quantum-fluid",
  title: "A quantum fluid under control",
  tab: "Quantum fluid",
  kind: "research",
  line: "Stir a flat box of rubidium, take its sound out and keep the vortices.",
  model: "One wave for all the atoms, by the Gross–Pitaevskii equation in a plane. It leaves out atoms outside the condensate, and correlations between atoms.",
  shape: "desk",
  thumb: { from: 0, to: 24, seconds: 6, width: 680 },
  groups: [["fluid", "Fluid"], ["stir", "Stir"], ["loop", "Loop"], ["camera", "Camera"], ["view", "View"]],
  params: {
    start: choice("Start with", [["random", "Vortices anywhere"], ["pairs", "Close pairs"], ["groups", "Groups"], ["clusters", "Two large whirls"], ["same", "All turning one way"], ["quench", "A sudden quench"], ["storm", "A wild flow"], ["calm", "No vortices"]], "random", {
      group: "fluid",
    }),
    vortices: range(({ start }) => (start === "quench" ? "Vortices at the start, about" : "Vortices at the start"), [2, 200, 2], 48, { group: "fluid", whole: true, text: count, when: (p) => WITH_VORTICES.includes(p.start) }),
    groups: range("Groups along each side", [2, 8, 2], 6, { group: "fluid", whole: true, when: (p) => p.start === "groups", text: String }),
    shake: range("Sound at the start", [0, 0.8, 0.05], 0.35, { group: "fluid", text: (v) => (v ? `${v.toFixed(2)} rad` : "none") }),
    trap: choice("Walls", [["box", "Square box"], ["disc", "Round box"], ["ring", "Ring"]], "box", { group: "fluid" }),
    flow: range("Flow round the ring", [0, 24, 1], 12, { group: "fluid", whole: true, when: (p) => p.trap === "ring", text: (v) => (v ? `${v} turn${v === 1 ? "" : "s"} of the phase` : "none") }),
    barrier: choice("In the way", [["none", "Nothing"], ["wall", "A wall with two gates"], ["pins", "Pins"]], "none", { group: "fluid", when: (p) => p.trap === "box" }),
    healing: range("Healing length $\\xi$", [0.25, 0.8, 0.001], 0.327, {
      group: "fluid", text: (v, p) => `${v.toFixed(2)} µm, ${densityFor(p).toFixed(0)} atoms/µm²`,
      note: "The size of a vortex's core, $\\xi = 1/\\sqrt{\\tilde g n}$. The density $n$ follows from it and from the squeeze: a longer $\\xi$ is a thinner gas.",
    }),
    squeeze: range("Squeezed flat by a trap of", [1, 8, 0.1], 4, { group: "fluid", text: (v) => `${v.toFixed(1)} kHz` }),
    box: range("Side of the box", [30, 150, 1], 74, {
      group: "fluid", text: (v, p) => `${Math.round(v)} µm, ${Math.round(v / p.healing)} $\\xi$`, note: "Above about 265 $\\xi$ it takes four times as many points and runs slowly.",
      limits: ({ healing }) => [30, Math.max(Math.min(150, WIDEST * healing), 30)],
    }),

    stir: choice("Put energy in with", [["none", "Nothing"], ["spoon", "One beam in a circle"], ["comb", "A comb of beams"], ["paddles", "Many small paddles"], ["lattice", "A shaken lattice"], ["random", "Random light"], ["tilt", "A box that is shaken"]], "none", { group: "stir" }),
    speed: range("Speed of the beams, against sound", [0.1, 1.4, 0.05], 0.55, { group: "stir", text: (v) => `${v.toFixed(2)} $c$`, when: beams }),
    paddles: range("Paddles along each side", [2, 8, 2], 4, { group: "stir", whole: true, when: (p) => p.stir === "paddles", text: String }),
    long: range("Wavelength of the light", [2, 74, 0.1], 9, { group: "stir", log: true, text: micro, when: (p) => p.stir === "lattice" || p.stir === "random", note: "Energy goes in as sound of this length." }),
    swing: range("How far the light swings", [0.01, 1, 0.01], 0.1, { group: "stir", log: true, text: depths, when: lit }),
    beat: range("How fast, against sound of that length", [0.2, 2, 0.05], 1, { group: "stir", text: (v) => `${v.toFixed(2)}×`, when: lit, note: "At 1 it is in step with that sound and drives it hardest. For the box it is the sound that fits in once." }),
    beam: range("Width of a beam", [0.8, 5, 0.1], 1.6, { group: "stir", text: micro, note: "Its radius, where the light is down to $1/e^2$. Also for the one in your hand." }),
    height: range("How hard a beam pushes", [0.3, 10, 0.1], 4, { group: "stir", log: true, text: (v) => `${v.toFixed(1)} μ`, note: "Against the chemical potential μ. Above 1 it makes a hole in the fluid." }),
    follow: range("Your beam goes at most", [0.1, 2, 0.05], 1.3, { group: "stir", text: (v) => `${v.toFixed(2)} $c$`, note: "Drag on the fluid. The beam comes after the pointer no faster than this, and says how fast it is. Below about half of $c$ no vortices come off." }),
    feed: range("Let the loop feed waves", [0, 800, 10], 0, { group: "stir", text: (v) => (v ? `${v} a second` : "no") }),
    feedAt: range("Length of the waves it feeds", [1.5, 30, 0.1], 8, { group: "stir", log: true, text: micro, when: (p) => p.feed > 0 }),

    loop: choice("Take the sound out by", [["off", "Nothing"], ["all", "A loop that sees all"], ["camera", "A loop with a camera"], ["warm", "A warm cloud"]], "all", { group: "loop" }),
    form: choice("How its potential damps", [["even", "Band-selective, $V \\propto \\partial n/\\partial t / k^2$"], ["scatter", "Like thermal atoms, $V \\propto \\partial n/\\partial t / k$"], ["local", "Each place by itself, $V \\propto \\partial n/\\partial t$"], ["lattice", "A lattice of one length"], ["switch", "Light on or off"]], "even", {
      group: "loop", when: cooling, brings: (form) => ({ depth: form === "switch" ? 0.02 : 0.5 }),
    }),
    rate: range(({ form, loop }) => (loop !== "warm" && ["scatter", "local"].includes(form) ? "How fast the shortest of them fade" : "How fast sound fades"), [10, 600, 10], 120, { group: "loop", log: true, text: (v) => `to a third in ${(1000 / v).toFixed(v > 200 ? 1 : 0)} ms`, when: (p) => p.loop !== "off" }),
    finest: range("It acts on waves from", [1.5, 30, 0.1], 2.8, { group: "loop", log: true, text: micro, when: (p) => cooling(p) && p.form !== "lattice" }),
    coarsest: range("up to", [2, ANY, 0.1], ANY, { group: "loop", log: true, text: (v) => (v < ANY ? micro(v) : "any length"), when: (p) => cooling(p) && p.form !== "lattice", note: "You can also drag the two ends of the band in the spectrum." }),
    grating: range("Wavelength of the lattice", [2, 74, 0.1], 9, { group: "loop", log: true, text: micro, when: (p) => cooling(p) && p.form === "lattice", note: "Its depth and its place follow the sound of that one length along $x$ and $y$, and no other. It holds down what a shaken lattice of the same length drives." }),
    depth: range("The strongest potential it can make", [0.005, 2, 0.005], 0.5, { group: "loop", log: true, text: depths, when: (p) => cooling(p) || p.feed > 0 }),
    delay: range("Delay of the loop", [0, 2, 0.05], 0, { group: "loop", text: (v) => (v ? `${v.toFixed(2)} ms` : "none"), when: (p) => cooling(p) || p.feed > 0, note: "Waves that turn by a quarter to three quarters in this time are fed and not cooled." }),
    wait: range("Before the loop starts", [0, 20, 0.5], 3, { group: "loop", text: (v) => (v ? `${v.toFixed(1)} ms` : "no wait"), when: (p) => p.loop !== "off" || p.feed > 0 }),

    light: range("Light from the camera", [0.1, 100, 0.1], 3, { group: "camera", log: true, off: (p) => p.loop !== "camera", text: (v, p) => `heats by ${(v * p.kick < 1 ? (v * p.kick).toFixed(1) : Math.round(v * p.kick))} nK a second`, note: "For the loop with a camera. More light shows more and kicks the atoms harder." }),
    kick: range("Kicks, against the least there must be", [0, 10, 0.1], 1, { group: "camera", off: (p) => p.loop !== "camera", text: (v) => `${v.toFixed(1)}×`, note: "The back-action of the light. Below 1 no camera can do it." }),
    efficiency: range("Light that reaches the camera", [2, 100, 1], 60, { group: "camera", off: (p) => p.loop !== "camera", text: (v) => `${Math.round(v)}%` }),
    blur: range("Blur of its pictures", [0.5, 6, 0.1], 1, { group: "camera", off: (p) => p.loop !== "camera", text: micro, note: "The width σ of the blur $e^{-r^2/2\\sigma^2}$. A finer picture shows shorter waves and kicks each atom harder." }),
    trust: range("The filter's trust in a picture", [0.1, 10, 0.1], 1, { group: "camera", log: true, off: (p) => p.loop !== "camera", text: (v) => `${v < 0.95 ? v.toFixed(1) : +v.toFixed(1)}× the best`, note: "The Kalman filter weighs each picture against what it expects. At 1 it weighs them as the noise asks for." }),
    memory: range("It averages over at most", [1, 200, 1], 200, { group: "camera", log: true, off: (p) => p.loop !== "camera", text: (v) => (v < 200 ? `${Math.round(v)} ms` : "any time") }),
    still: range("It takes for a hole what stays for", [1, 50, 1], 6, { group: "camera", log: true, off: (p) => p.loop !== "camera", text: (v) => `${Math.round(v)} ms`, note: "Vortices hardly move, and the loop leaves alone what does not." }),

    large: choice("Large picture", [["fluid", "Fluid"], ["waves", "Fluid in k-space"], ["push", "Loop's potential"], ["pushk", "Potential in k-space"]], "fluid", { group: "view" }),
    views: several("Also show", [["push", "Loop's potential"], ["pushk", "Potential in k-space"], ["waves", "Fluid in k-space"], ["flux", "Energy between scales"]], "none", { group: "view" }),
    show: choice("Colour the fluid by", [["phase", "Phase and density"], ["density", "Density alone"], ["bare", "No marks"]], "phase", { group: "view", look: true }),
    colours: choice("Colours of a density", [["grey", "Grey"], ["lipari", "Lipari"], ["heat", "Heat"]], "lipari", { group: "view", look: true, when: ({ show, large, views }) => show === "density" || [large, ...chosen(views)].some((it) => it === "waves" || it === "pushk") }),
    curves: several("Energy of", [["vortical", "Vortices (incompressible)"], ["sound", "Sound (compressible)"], ["pressure", "Quantum pressure"], ["squeezed", "Squeezing"], ["kinetic", "All kinetic"]], "vortical+sound+pressure", {
      group: "view", look: true, note: "A press on a name above a chart does the same. Squeezing has no spectrum here, and all kinetic only one with the phase.",
    }),
    spectrum: choice("Spectrum", [["power", "Of the flow"], ["phase", "With the atoms' phase"]], "power", { group: "view", note: "Both after Bradley and others, Phys. Rev. A 106, 043322. With the phase the parts belong to the kinetic energy at each $k$, and it is worked out less often." }),
    average: range("Mean of the spectrum over", [0, 50, 0.5], 5, { group: "view", text: (v) => (v ? `${v.toFixed(1)} ms` : "no time") }),
    evenly: range("Mean of the number of vortices over", [0, 50, 0.5], 3, { group: "view", text: (v) => (v ? `${v.toFixed(1)} ms` : "no time") }),
    span: choice("Time axis", [[20, "20 ms"], [50, "50 ms"], [100, "100 ms"], [200, "200 ms"], [500, "500 ms"]], 20, { group: "view", look: true, whole: true }),
  },
  former: { density: (density, { squeeze }) => ({ healing: rubidium({ density: Math.min(Math.max(density, 10), 100), squeeze: Number(squeeze) }).length }) },
  presets: {
    "Clean up the sound": { ...PLAIN, shake: 0.35 },
    "Left alone": { ...PLAIN, loop: "off", shake: 0.35 },
    "Small whirls make large ones": { ...PLAIN, start: "groups", vortices: 144, groups: 6 },
    "Stirred for ever": { ...PLAIN, start: "calm", finest: 1.8, stir: "paddles", paddles: 4, speed: 0.5 },
    "Fed at one length": { ...PLAIN, start: "calm", finest: 4, feed: 500, feedAt: 9, shake: 0.1 },
    "One lattice shakes, another calms": { ...PLAIN, start: "calm", stir: "lattice", long: 9, swing: 0.03, beat: 1, form: "lattice", grating: 9, rate: 300 },
    "Turbulence after a quench": { ...PLAIN, start: "quench", vortices: 120, loop: "off" },
    "Round and round": { ...PLAIN, trap: "ring", flow: 16, start: "calm", shake: 0.2 },
    "A loop that is too slow": { ...PLAIN, start: "calm", delay: 0.8, shake: 0.2 },
  },
  clock: { unit: "ms", step: 0.5, most: 0.5, pace: (p, run) => (run?.fluid.n > 256 ? (run.card ? 2 : 0.9) : 3.4) },
  still: 12,
  heavy: true,
  limit: 1000,
  backends: ["js", "rust", "webgpu"],
  simulate: (params, more) => new Stirred(params, more),
  readings: ({ energies, plus, minus, alike, number, changes, flows, deep }) => ({
    vortices: plus + minus, plus, minus, alike, mean: number, made: changes.made, lost: changes.lost, vortical: energies.vortical, sound: energies.sound, pressure: energies.pressure, squeezed: energies.squeezed,
    up: Math.max(...flows.map((f) => f.up)), depth: deep,
  }),
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: "Drag through the fluid to push a beam through it.",
      label: "A square of fluid from above. Colour is its phase and brightness its density. Vortices are marked: a full disc turns anticlockwise, a ring clockwise. Beside it, the energy at each length scale, and over time with the number of vortices. Drag on the fluid to push a beam through it, or use the arrow keys, and Escape to let go.",
    }),
    chart: canvas(chart, { label: "What gives energy to the motion at large scales, for each scale: smaller whirls as a line, and beams, walls and loop as a dashed one" }),
  },
  words: [
    STORY,
    "Drag through the fluid to push a beam of light through it yourself. Slowly, it lets the beam pass without a trace. Faster than about half the speed of sound, vortices come off behind it, always in pairs that turn opposite ways.",
  ],
  tell: (frame, params) => {
    const { energies, plus, minus, alike, changes, unit, flows, deep } = frame;
    const n = plus + minus;
    const best = flows.reduce((a, b) => (b.up > a.up ? b : a));
    return {
      story: story(frame, params),
      figure: [count(n), n === 1 ? "vortex" : "vortices"],
      rows: [
        ["Left, right", `${plus}, ${minus}`],
        ["Made, lost", `${changes.made}, ${changes.lost}`],
        ["Vortex flow", cold(energies.vortical)],
        ["Sound flow", cold(energies.sound)],
        ["Like neighbours", n > 1 ? `${Math.round(100 * alike)}%` : "–"],
        ["Upward", best.up > 0.002 ? `${best.up.toFixed(2)} nK/s` : "none"],
        ["Potential", deep ? `${(100 * deep).toFixed(deep < 0.1 ? 1 : 0)}% of μ` : "off"],
        ["Sound runs at", `${unit.speed.toFixed(1)} mm/s`],
      ],
    };
  },
  notes: [
    ["The model", "Rubidium-87 squeezed so flat that it moves in a plane only, in a box with steep walls, by the Gross–Pitaevskii equation: one wave ψ for all atoms. Its interaction strength is $\\tilde g = \\sqrt{8\\pi}\\,a/\\ell$, with the scattering length $a = 5.3\\,\\mathrm{nm}$ and the thickness $\\ell$ of the squeeze. The healing length $\\xi = 1/\\sqrt{\\tilde g n}$ is the size of a vortex's core. Every number here follows from $\\xi$, the squeeze and the size of the box, all three under Fluid."],
    ["The loop", "It watches how fast the density changes and answers with a potential, wave by wave: $V = 2\\Gamma/k^2$ times the rate of change, in units of the fluid. That takes energy out at the rate $\\sum(2\\Gamma/k^2)|\\partial n/\\partial t|^2$, so a sound wave fades as $e^{-\\Gamma t}$ at any length that you choose, and is fed where Γ is below zero. Potentials act on the density. A vortex's flow does not change the density, so the loop cannot touch it, apart from the small hole at its core that moves along. While a sound wave fades to a third, a pair of vortices $12\\xi$ apart comes closer by about a hundredth of that, and a wider pair by still less."],
    ["With a camera", "The loop then knows only blurred, noisy pictures. It takes each wave for an oscillator and follows it with a Kalman filter, as in Calming a condensate. The light shakes the phase of the atoms at random, as it must. At this density a long wave comes down to about one quantum of sound, while the light heats the shorter ones, which the camera cannot see. This is one wave with noise put in by hand and no full quantum treatment."],
    ["Ways to damp", "Every potential of the loop goes by how fast the density changes, and what differs is how strongly each wave is weighed. With $1/k^2$ sound of all lengths in the band fades alike. With $1/k$ short waves fade faster, which is what thermal atoms do that scatter off the fluid without joining it. With no weight each place answers to its own density alone. A lattice acts on waves of one length only, and light that is on or off cools as long as it is weak. The potential that the loop makes at this moment, in space and in k-space, is under View."],
    ["The spectrum", "The flow is weighed by the square root of the density and split into a part without divergence, which is that of vortices (incompressible), and one without curl, which is that of sound (compressible). Each is worked out at 100 wave numbers at once from how the flow at one place goes with the flow at another, after Bradley and others, with no sorting into rings. The curves are a mean over the last few milliseconds, as long as you set it. With the atoms' phase the parts are those of the kinetic energy, and what two parts make together is left out of the picture. The guide lines are slopes to compare with: $k^{-5/3}$ for a cascade and $k^{-3}$ for the cores of vortices, which are there in any fluid with vortices. A slope alone proves no cascade."],
    ["Does energy climb to larger scales?", "The chart of the energy between scales, under View, measures it. The flow is smoothed over each length, and the stresses that the smoothing hides show how much energy the smaller whirls hand up. Vortices that start in groups of one sign do hand energy up, for tens of milliseconds, as the groups merge. Vortices strewn at random pass it up at one moment and down at another. Under steady stirring a little climbs past the distance between the paddles, about a hundredth of what the beams put in, and the beams feed the large scales directly about as strongly. Worked out ahead in boxes up to 300 µm wide, until the large scales no longer grew, it climbs to about three times the distance between the paddles and hardly further, however wide the box. The paddles shed vortices of both signs side by side, and these do not gather into larger whirls. So this is no inverse cascade, which would hand on the same energy over a wide range of scales. The guide in the documentation has the numbers."],
    ["A warm cloud instead", "A gas of warm atoms around the fluid also damps sound, at all lengths alike, in the usual simple model of a damped Gross–Pitaevskii equation. It rubs on vortices too: for the same damping of sound, a pair closes in at least six times as fast as with the loop."],
    ["How it is worked out", "Split steps on 256 × 256 points about a healing length apart, or fewer for a small box and 512 × 512 for a large one, by JavaScript, Rust or a graphics card, whichever turns out fastest. Vortices are places that the phase winds around once. One is followed from look to look, and counts as made or lost only if it lasts. Without colour the picture is what a camera would see, with its contrast raised."],
    ["Checks", "The steps, the spectra and the flow of energy between scales agree with a program written apart from this one. Sound swings at Bogoliubov's frequency and fades at the rate the loop is asked for, a pair of vortices moves as fast as its formula says, and energy and atoms are kept when nothing acts on them. What becomes of the energy under stirring comes from these simulations alone, and has not been held against a measurement."],
    ["Where it stops being right", "One wave stands for all atoms, so none are outside the condensate, none are lost, and no two are correlated. The third direction is left out, which is safe as long as the squeeze is strong against the push of the atoms. The warm cloud is a friction, with no motion of its own. So a real fluid at the same settings will differ, most of all a warm one."],
  ],
});

function story({ energies, plus, minus, alike, changes, late, flows, waits }, { loop, stir, start, feed, delay, finest, form, grating, long }) {
  const n = plus + minus;
  if (waits && stir === "none") return n ? "Sound and vortices share the box. The brighter and darker patches that run through it are sound. The marked points that hardly move are vortices. The loop is about to start." : "Sound runs through the box. The loop is about to start.";
  const hot = energies.sound > 0.6 * energies.vortical;
  if (cooling({ loop }) && delay > 0.25 && stir === "none" && feed === 0) return "The loop answers too late. By the time its push arrives, the short waves have swung on by more than a quarter of a turn, so the push drives them where it was to stop them. Waves slow enough for the delay are still cooled.";
  if (feed > 0) return "The loop pushes in step with waves of one length and makes them grow, until its potential can go no higher. Tall waves steepen, and dark lines in the density can break up into vortices.";
  if (stir === "paddles") return "Small paddles turn in opposite ways. Each leaves vortices behind, and the loop takes away the sound that they and the vortices make. After a while nearly as many vortices are lost as made.";
  if (stir === "lattice") return form === "lattice" && cooling({ loop }) && Math.abs(Math.log(grating / long)) < 0.1 ? "The light shakes the fluid at one length, in step with its sound. The loop answers with a lattice of the same length and holds it down." : "The light shakes the fluid at one length. In step with sound of that length it drives it hard, and tall waves break up into shorter ones.";
  if (stir === "random") return "Light with waves of one length that run every way shakes the fluid. Sound of that length grows, and sound of other lengths out of that.";
  if (stir === "tilt") return "The whole box is shaken to and fro. The longest sound that fits into it swings from wall to wall.";
  if (stir !== "none") return changes.made > 4 ? "Vortices come off behind the beams, in pairs or small groups. When two that turn opposite ways meet, both are gone, and what is left of them is a burst of sound." : "The beams push the fluid aside. Below a critical speed it closes behind them without a trace. Above it, vortices come off.";
  if (n === 0) return loop === "off" ? "No vortices, only sound. It runs from wall to wall and does not fade, since nothing in a superfluid stops it." : energies.sound < 0.01 ? "It is calm. Drag through it to stir it up." : "No vortices, only sound, and that is fading. Drag through it to stir it up.";
  if (start === "groups") {
    const up = Math.max(...flows.map((f) => f.up));
    return up > 0.5 && late > 10 ? "Neighbouring groups that turn the same way run into each other and merge, and their energy moves to larger whirls. Nothing drives this: it is what vortices of one sign do in two dimensions." : "Groups of vortices that turn the same way lie like a chessboard. Each group is one larger whirl.";
  }
  if (loop === "off") return hot || late < 8 ? "Sound and vortices share the box. Left alone, the sound stays, and each pair of vortices that meets and vanishes adds to it." : "The sound stays. Where a pair of vortices meets and vanishes, it goes off as a ring of more.";
  if (loop === "warm") return "A warm cloud rubs on everything. The sound fades, and the vortices are pulled together too, so more of them vanish.";
  if (loop === "camera") return "The loop sees only noisy, blurred pictures. It calms the long waves, but the camera's own light keeps shaking the atoms, and waves shorter than it can see stay or grow.";
  if (energies.sound > 0.12 * energies.vortical) return `The loop pushes against every ripple longer than ${micro(finest)} as it comes by. The ripples fade, and the vortices hardly notice.`;
  return alike < 0.35 ? `The sound longer than ${micro(finest)} is gone, and what is left is mostly vortices. Most have paired up with one that turns the other way.` : `The sound longer than ${micro(finest)} is gone, and what is left is mostly vortices, carried around by each other's flow.`;
}
