// Atoms in a double well, read by light: one pulse at a time, each of them exact, or so many weak pulses that they make a photocurrent. demos/parts/meter.js has the
// physics, demos/parts/two-mode.js how the atoms move by themselves, demos/parts/meter-run.js what goes on here, demos/parts/meter-view.js the picture, and docs/measurement.md derives it all.

import { STORY, choice, define, range } from "./kit/define.js";
import { signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { axisOf, nondemolition, strongest } from "./parts/meter.js";
import { Current, Pulses, fitting, optimised, tuned, unpicked } from "./parts/meter-run.js";
import { drag, draw } from "./parts/meter-view.js";
import { guide } from "./parts/meter-guide.js";

const pulsed = (p) => p.runMode === "pulses";
const flowing = (p) => !pulsed(p);
const degrees = (v) => `${Math.round(v)}°`;
const short = (v) => (v < 0.0995 ? v.toFixed(v < 0.00995 ? 4 : 3) : v.toFixed(2));
const two = (v) => v.toFixed(2);
const aimed = (p) => ["spin", "cat"].includes(p.preparation) || (p.preparation === "mixed" && p.mixed < 100);
const homodyne = (p) => flowing(p) || p.detector === "quadrature";
const spinOf = (p) => (axisOf({ coupling: pulsed(p) ? p.coupling : p.interaction }) === "x" ? "Jx" : "Jz");

/** What every preset starts from, so that none keeps what the one before it had set. */
const PLAIN = {
  runMode: "pulses", count: 100, preparation: "spin", tilt: 90, azimuth: 0, relative: 0, left: 50, probe: "coherent", amplitude: 3, photons: 1, sign: "even", squeeze: 0.7,
  coupling: "phase", interaction: "phase", shift: "cancel", phase: 0.05, detector: "quadrature", angle: 90, sending: "single", train: 40, tune: "hand", rate: 2, pulses: 2000, efficiency: 1,
  mixed: 100, applies: "replay", flight: "shown", motion: "off", tunnel: 0.3, repulsion: 0, course: "held", tunnelEnd: 0.3, repulsionEnd: 0, panel: "course", axes: "auto", moveJ: 0, moveY: 0, atomsAs: "ball", gap: "hidden",
};
const moving = (p) => p.motion === "on";
const ramped = (p) => moving(p) && p.course === "ramp";
const fixed = (p) => p.axes === "fixed";
const far = (p) => (pulsed(p) ? 3.2 : 200); // of a gap between two pulses, or of a run
const turned = (v) => `${signed(v, 2)} rad`;
/** As many pulses as a change of a setting can go over again in a few seconds: a mixture that moves takes the longest. */
const many = (p) => (moving(p) && (p.preparation === "mixed" || p.efficiency < 1) && p.count > 40 ? 3000 : 10000);
const each = (p) => (pulsed(p) ? "τ to the next pulse" : "$T$ of the run");

export default define({
  name: "quantum-measurement",
  title: "Quantum measurement",
  tab: "Measurement",
  line: "Read a double well of atoms with light, one pulse at a time or as a current.",
  modes: "runMode",
  shape: "full",
  compact: true,
  oneRow: true,
  backends: ["js"],
  groups: [["atoms", "Atoms"], ["move", "Motion"], ["light", "Light"], ["meet", "Coupling"], ["read", "Detector"], ["plots", "Plots"]],
  params: {
    runMode: choice("Measure", [["pulses", "One pulse at a time"], ["continuous", "Continuously"]], "pulses"),
    // what a hand turns most stands above the groups
    phase: range((p) => (tuned(p) ? "Strength by hand, not used now" : "Strength of a pulse, $\\varphi = \\lambda t$"), [0.001, 1.6, 0.001], PLAIN.phase, { log: true, when: pulsed, text: short, limits: (p) => [0.001, strongest(p)], off: tuned }),
    rate: range("Strength of the whole run, $\\kappa T$", [0.001, 100, 0.001], PLAIN.rate, { log: true, when: flowing, text: short }),
    pulses: range("Shared out over", [4, 10000, 1], PLAIN.pulses, { log: true, whole: true, when: flowing, limits: (p) => [4, many(p)], text: (v) => `${v} pulses` }),
    applies: choice("A changed setting counts", [["replay", "For all pulses again"], ["next", "From the next pulse"]], PLAIN.applies),

    count: range("Atoms", [1, 100, 1], PLAIN.count, { group: "atoms", whole: true }),
    preparation: choice("They start as", [["spin", "Coherent"], ["number", "Fock"], ["noon", "NOON"], ["cat", "Cat"], ["mixed", "Mixed"]], PLAIN.preparation, {
      group: "atoms", brings: (v) => ({ tilt: v === "cat" ? 40 : 90, relative: 0 }),
    }),
    mixed: range("Share of the fully mixed state", [0, 100, 5], PLAIN.mixed, { group: "atoms", when: (p) => p.preparation === "mixed", text: (v) => (v === 100 ? "100%, every split alike" : `${v}%, the rest coherent`) }),
    left: range("On the left", [0, 100, 1], PLAIN.left, { group: "atoms", whole: true, limits: (p) => [0, p.count], when: (p) => p.preparation === "number", text: (v, p) => `${v}, so $J_z$ = ${signed(v - p.count / 2, p.count % 2)}` }),
    tilt: range((p) => (p.preparation === "cat" ? "Polar angle, θ and 180° − θ" : "Polar angle θ"), [0, 180, 5], PLAIN.tilt, { group: "atoms", text: degrees, when: aimed }),
    azimuth: range("Phase between the wells", [-180, 180, 5], PLAIN.azimuth, { group: "atoms", text: degrees, when: aimed }),
    relative: range("Phase of the superposition", [0, 360, 15], PLAIN.relative, { group: "atoms", text: degrees, when: (p) => ["noon", "cat"].includes(p.preparation) }),

    motion: choice("Left to themselves, the atoms", [["off", "Stay as they are"], ["on", "Tunnel and repel"]], PLAIN.motion, { group: "move" }),
    tunnel: range((p) => `Tunnelling Ω, times ${each(p)}`, [-200, 200, 0.05], PLAIN.tunnel, { group: "move", when: moving, limits: (p) => [-far(p), far(p)], text: turned }),
    repulsion: range((p) => `Repulsion $N\\chi$, times ${each(p)}`, [-200, 200, 0.05], PLAIN.repulsion, { group: "move", when: moving, limits: (p) => [-far(p), far(p)], text: turned }),
    course: choice("Over the run", [["held", "Both are held"], ["ramp", "They change evenly"]], PLAIN.course, { group: "move", when: moving }),
    tunnelEnd: range("Tunnelling at the end", [-200, 200, 0.05], PLAIN.tunnelEnd, { group: "move", when: ramped, limits: (p) => [-far(p), far(p)], text: turned }),
    repulsionEnd: range("Repulsion at the end", [-200, 200, 0.05], PLAIN.repulsionEnd, { group: "move", when: ramped, limits: (p) => [-far(p), far(p)], text: turned }),

    probe: choice("Each pulse starts as", [["coherent", "Coherent"], ["squeezed", "Squeezed"], ["cat", "Cat"], ["fock", "Fock"]], PLAIN.probe, { group: "light" }),
    amplitude: range("Amplitude α", [0, 6, 0.1], PLAIN.amplitude, { group: "light", when: (p) => p.probe !== "fock", limits: (p) => [p.probe === "cat" ? 0.4 : 0, 6], text: (v) => `${v.toFixed(1)}, $\\alpha^2 = ${(v * v).toFixed(1)}$` }),
    photons: range("Photons", [0, 20, 1], PLAIN.photons, { group: "light", whole: true, when: (p) => p.probe === "fock" }),
    squeeze: range("Squeezing $r$", [-1.2, 1.2, 0.05], PLAIN.squeeze, { group: "light", when: (p) => p.probe === "squeezed", text: (v) => `${signed(v, 2)}, ${Math.abs(v) < 0.02 ? "none" : v > 0 ? "$x$ sharper" : "$y$ sharper"}` }),
    sign: choice("Its two halves", [["even", "$|\\alpha\\rangle + |-\\alpha\\rangle$"], ["odd", "$|\\alpha\\rangle - |-\\alpha\\rangle$"], ["split", "$|\\alpha\\rangle + i|-\\alpha\\rangle$"]], PLAIN.sign, { group: "light", when: (p) => p.probe === "cat" }),

    coupling: choice("Entangle by", [["phase", "$H = -\\lambda J_z b^{\\dagger}b$, phase shift"], ["push", "$H = -\\lambda J_z x$, push"], ["across", "$H = -\\lambda J_x b^{\\dagger}b$, phase shift by $J_x$"], ["swap", "$H = \\lambda (J_+b + J_-b^{\\dagger})$, exchange"]], PLAIN.coupling, { group: "meet", when: pulsed }),
    interaction: choice("Entangle by", [["phase", "$H = -\\lambda J_z b^{\\dagger}b$, phase shift"], ["push", "$H = -\\lambda J_z x$, push"], ["across", "$H = -\\lambda J_x b^{\\dagger}b$, phase shift by $J_x$"]], PLAIN.interaction, { group: "meet", when: flowing }),
    shift: choice("Mean light shift of the atoms", [["cancel", "Taken out"], ["keep", "Left in"]], PLAIN.shift, { group: "meet" }),

    detector: choice("Read", [["quadrature", "A quadrature"], ["count", "The photon number"]], PLAIN.detector, { group: "read", when: pulsed }),
    angle: range("Quadrature $x \\cos \\theta + y \\sin \\theta$, at $\\theta =$", [0, 180, 5], PLAIN.angle, { group: "read", when: homodyne, off: (p) => pulsed(p) && tuned(p), text: (v) => (v === 90 ? "90°, $y$" : v === 0 ? "0°, $x$" : degrees(v)) }),
    tune: choice("Strength and angle of each pulse", [["hand", "As set"], ["best", "The most telling"]], PLAIN.tune, { group: "read", when: (p) => pulsed(p) && p.coupling !== "swap" && p.detector === "quadrature" }),
    sending: choice("Send", [["single", "A pulse at each press"], ["train", "One after the other"]], PLAIN.sending, { group: "read", when: pulsed }),
    train: range("Pulses in a run, at most", [5, 200, 1], PLAIN.train, { group: "read", whole: true, when: pulsed }),
    flight: choice("Show a pulse", [["shown", "On its way through"], ["instant", "Instantly"]], PLAIN.flight, { group: "read", when: pulsed }),
    efficiency: range("Light that is detected, $\\eta$", [0.05, 1, 0.05], PLAIN.efficiency, { group: "read", when: flowing, text: (v) => `${Math.round(100 * v)}%` }),

    panel: choice("Lower chart", [["course", "Pulse after pulse"], ["estimate", "From reading to estimate"], ["widths", "Widths and correlation"], ["tells", "What the next pulse tells"]], PLAIN.panel, { group: "plots", look: true, when: pulsed }),
    gap: choice("Error of the estimate, $\\Delta(J - J_\\mathrm{est})$", [["hidden", "Hidden"], ["shown", "Shown"]], PLAIN.gap, { group: "plots", look: true, when: (p) => pulsed(p) && p.panel === "widths" }),
    atomsAs: choice("Show the atoms by", [["ball", "Wigner function"], ["dicke", "Dicke states"]], PLAIN.atomsAs, { group: "plots", look: true }),
    axes: choice("Axis limits", [["auto", "Follow the data"], ["fixed", "Fixed"]], PLAIN.axes, { group: "plots", look: true }),
    moveJ: range("Map of readings, moved along the spin by", [-100, 100, 0.5], PLAIN.moveJ, { group: "plots", look: true, exact: true, limits: (p) => [-p.count, p.count], text: (v) => signed(v, 1) }),
    moveY: range("and along the readings by", [-100, 100, 0.5], PLAIN.moveY, { group: "plots", look: true, exact: true, text: (v) => signed(v, 1) }),
    jLow: range("Spin from", [-50, 50, 0.5], -20, { group: "plots", look: true, when: fixed, exact: true, limits: (p) => [-p.count / 2, p.count / 2], text: (v) => signed(v, 1) }),
    jHigh: range("Spin to", [-50, 50, 0.5], 20, { group: "plots", look: true, when: fixed, exact: true, limits: (p) => [-p.count / 2, p.count / 2], text: (v) => signed(v, 1) }),
    yReach: range("Readings, and the plane of the light, up to", [1, 40, 0.5], 6, { group: "plots", look: true, when: fixed, exact: true, text: (v) => `±${v}` }),
    currentReach: range("Photocurrent up to", [1, 1000, 1], 150, { group: "plots", look: true, log: true, whole: true, when: (p) => fixed(p) && flowing(p), exact: true, text: (v) => `±${v}` }),
    chanceTop: range("Chances up to", [0.02, 1, 0.02], 0.6, { group: "plots", look: true, when: fixed, exact: true, text: two }),
  },
  presets: {
    "Squeeze a spin by looking": { ...PLAIN },
    "Which well? A NOON state": { ...PLAIN, preparation: "noon", phase: 0.0314 },
    "Fade a cat of atoms": { ...PLAIN, preparation: "cat", tilt: 40, phase: 0.006 },
    "One photon turns and tells nothing": { ...PLAIN, probe: "fock", photons: 1, shift: "keep", phase: 0.8 },
    "Too strong: the phase folds over": { ...PLAIN, preparation: "noon", phase: 0.0628 },
    "Push instead, with squeezed light": { ...PLAIN, coupling: "push", probe: "squeezed", amplitude: 0, squeeze: -1, phase: 0.1 },
    "Atoms that trade places with photons": { ...PLAIN, coupling: "swap", preparation: "number", left: 100, probe: "coherent", amplitude: 0, phase: 0.15, detector: "count" },
    "Weak pulses: the light sets the width": { ...PLAIN, amplitude: 1, sending: "train", panel: "widths" },
    "From a mixture to one split": { ...PLAIN, preparation: "mixed", phase: 0.03, sending: "train" },
    "The fastest way to one split": { ...PLAIN, preparation: "mixed", tune: "best", sending: "train", train: 10, panel: "widths" },
    "Read while they tunnel": { ...PLAIN, tilt: 45, phase: 0.03, sending: "train", motion: "on", tunnel: 0.3 },
    "Watch a collapse": { ...PLAIN, runMode: "continuous" },
    "Too few pulses for the limit": { ...PLAIN, runMode: "continuous", pulses: 12 },
    "Light that is never Gaussian": { ...PLAIN, runMode: "continuous", interaction: "push", probe: "fock", photons: 2 },
    "A hundred atoms, hardly watched": { ...PLAIN, runMode: "continuous", rate: 0.1 },
    "Watched into a pure state": { ...PLAIN, runMode: "continuous", preparation: "mixed", rate: 4, pulses: 4000, amplitude: 6 },
    "Half the light lost": { ...PLAIN, runMode: "continuous", rate: 4, amplitude: 6, efficiency: 0.5 },
    "Tunnelling, watched": { ...PLAIN, runMode: "continuous", tilt: 45, amplitude: 6, rate: 0.3, motion: "on", tunnel: 12.5 },
    "Repulsion keeps them on one side": { ...PLAIN, runMode: "continuous", tilt: 45, amplitude: 6, rate: 0.1, motion: "on", tunnel: 12.5, repulsion: 50 },
  },
  chapters: {
    "Pulse by pulse": ["Squeeze a spin by looking", "Which well? A NOON state", "Fade a cat of atoms", "One photon turns and tells nothing", "Too strong: the phase folds over", "Push instead, with squeezed light", "Atoms that trade places with photons", "Weak pulses: the light sets the width", "From a mixture to one split", "The fastest way to one split", "Read while they tunnel"],
    Continuously: ["Watch a collapse", "Too few pulses for the limit", "Light that is never Gaussian", "A hundred atoms, hardly watched", "Watched into a pure state", "Half the light lost", "Tunnelling, watched", "Repulsion keeps them on one side"],
  },
  clock: { unit: "pulses", pace: (p) => (pulsed(p) ? (p.sending === "train" ? 0.8 : 1.1) : 1 / 14), step: 1, rest: null },
  still: 3,
  thumb: { params: { ...PLAIN, sending: "train", count: 20, amplitude: 2, phase: 0.08 }, from: 0, to: 5, width: 900 },
  simulate: (p, more) => new Run(p, more),
  buttons: [
    { label: "Send a pulse", act: "send", main: true, play: true, when: (p) => pulsed(p) && p.sending === "single" },
    { label: "Optimise", press: optimise, key: "o", when: pulsed, why: unpicked },
    { label: "Centre the map", set: () => ({ moveJ: 0, moveY: 0 }), when: (p) => Boolean(p.moveJ || p.moveY) },
  ],
  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: 0.6, pitch: 0.32 }), low: -1.4, high: 1.4, hand: { ...drag, cursor: "grab" }, hint: "Drag a ball to turn it, or the map of readings to move it.",
      label: "The Wigner function of the atoms on a ball, over that of the light in its plane: before a pulse, once the two are entangled, and after the reading. Beside them, how the reading goes with the split of the atoms, and the record so far. Drag to turn the balls, or use the arrow keys. Drag the map of readings to move its axes, or set that under Plots.",
    }),
  },
  tools: (view, box) => {
    record(view, box);
    guide(view, { PLAIN, presets: view.demo.presets });
  },
  readings: (f, p) => finite(f.mode === "pulses"
    ? { pulses: f.record.length, reading: f.last?.reading, mean: f.read ? f.last.mean : f.before.mean, spread: f.read ? f.last.spread : f.before.spread, fit: f.fits?.at(-1), purity: f.purity, resolves: f.resolves, turn: f.turn, estimate: f.read ? f.here.guess : null, correlation: f.here.correlation, width: f.here.width, state: f.read ? f.here.is.purity : f.here.was.purity }
    : { pulses: f.k, mean: f.k ? f.lines.exact[f.k - 1] : f.start.mean, limit: f.k ? f.lines.limit[f.k - 1] : f.start.mean, fit: f.k ? f.lines.fit[f.k - 1] : null, kalman: f.k ? f.lines.kalman[f.k - 1] : f.start.mean, like: f.like, phase: f.phase, resolves: f.resolves, read: f.share, purity: f.purity }),
  words: [
    STORY,
    "Red is where a Wigner function is above zero and blue where it is below. Drag a ball to turn them all, or the map of readings to move its axes. The dot inside is where the spin points on average. In the charts, colours only tell curves apart: blue for the state, orange for readings and what is made of them, green for purity, errors and Kalman's filter.",
  ],
  tell,
  notes: [
    ["The atoms", "$N$ atoms share two wells, so they are one spin of length $N/2$. Its top is all of them on the left and its bottom all on the right: $J_z = (n_L - n_R)/2$. Its equator has them evenly split, and the angle there is the phase between the wells. Unless Motion is switched on, nothing happens to the atoms between pulses. Mixed atoms start in any split with the same chance and with no phase between the splits, in whole or for a share.", "measurement/#the-atoms-and-the-light"],
    ["One reading is one operator", "After a reading of $y$ the state is $K\\psi$, made a state again, with $K = \\langle y|U|\\mathrm{light}\\rangle$. This is a Kraus operator. With the three couplings that leave what they read alone, $K$ only multiplies the amplitude of each $m$ by one number, $\\langle y|u_m\\rangle$, where $|u_m\\rangle$ is the light once atoms at $m$ have met it. An exchange evolves both together first, and then $K$ moves atoms as well.", "measurement/#one-reading"],
    ["From a reading to an estimate", "Atoms at $m$ turn the light by $\\varphi_m$, so for coherent light the mean of $y$ is $\\sqrt{2}\\,\\alpha \\sin(\\varphi_m)$. While $\\varphi_m$ is small the sine is a straight line, and $y = \\sqrt{2}\\,\\alpha\\varphi\\,m$ turns round to $J_\\mathrm{est} = y/(\\sqrt{2}\\,\\alpha\\varphi)$. The noise of the light, $1/2$ in $y$, makes this estimate uncertain by $1/(2\\alpha\\varphi)$. The lower chart “From reading to estimate” shows each step.", "measurement/#from-a-reading-to-an-estimate"],
    ["When the phase wraps", "The straight line first bends away from the sine, and $J_\\mathrm{est}$ comes out too small by about $\\varphi^2m^3/6$. Up to a quarter turn, $|\\varphi_m| < 90$°, the sine can still be inverted. Beyond that it comes down again: $m$ and $\\pi/\\varphi - m$ have the same mean reading, so one $y$ fits several $m$ and no formula can tell them apart. The rings on the map mark them all, faint where there are no atoms. All splits are on the safe side if $\\varphi N < \\pi$. The state itself stays right either way, since it does not go by the estimate, and can be left in several places at once.", "measurement/#where-the-phase-wraps"],
    ["Why repeated readings say less and less", "An estimate $J_\\mathrm{est}$ is $J_z$ plus the noise of the light, so the variances add: $\\mathrm{Var}\\,J_\\mathrm{est} = \\mathrm{Var}\\,J_z + 1/(4\\alpha^2\\varphi^2)$. Each reading narrows $P(J_z)$, but the light's part is the same every time. With weak pulses it is by far the larger, so the width of $p(J_\\mathrm{est})$ hardly changes. In general it shrinks to the light's part and no further. What does fall is the correlation $r$ of $J_\\mathrm{est}$ with $J_z$, where $r^2 = \\mathrm{Var}\\,J_z / \\mathrm{Var}\\,J_\\mathrm{est}$. For Gaussian shapes a reading moves $\\langle J_z\\rangle$ by the share $r^2$ of the way to $J_\\mathrm{est}$ and takes the share $r^2$ off the variance. Near a Fock state $r$ is close to zero: the readings are the light's noise and the atoms stay where they are.", "measurement/#why-repeated-readings-say-less-and-less"],
    ["The error of an estimate", "$\\mathrm{Var}(J_z - J_\\mathrm{est}) = \\mathrm{Var}\\,J_z + \\mathrm{Var}\\,J_\\mathrm{est} - 2r \\sqrt{\\mathrm{Var}\\,J_z\\,\\mathrm{Var}\\,J_\\mathrm{est}}$. While the mean reading is a straight line, the error is the light's noise and nothing else, so this is $\\sigma^2 = 1/(4\\alpha^2\\varphi^2) = (1 - r^2)\\,\\mathrm{Var}\\,J_\\mathrm{est}$. A correlation of 1 means that the estimates are spread by the atoms alone, and one of 0 that they are spread by the light alone. Under Plots, the widths can show it. If it is larger than the light's own noise, the phase has begun to fold.", "measurement/#the-error-of-an-estimate-and-its-correlation"],
    ["The next pulse, before it is sent", "Let a changed setting count from the next pulse, and turn any knob of the light, the coupling or the detector. The picture then shows the pulse that comes next: how it would be entangled with the atoms, what it could read, and with rings and dashed lines how wide its estimates and how strong its correlation would be. Nothing has been read yet. The chart “What the next pulse tells” shows the same for all strengths and all angles.", "measurement/#the-next-pulse-before-it-is-sent"],
    ["The fastest way to a Fock state", "A reading tells $-\\tfrac12\\,\\log_2(1 - r^2)$ bits if all is Gaussian. To learn as much from every pulse $r$ has to stay high, so the strength goes up as the atoms get narrower: $\\varphi \\propto 1/\\Delta J_z$, read across the way that the light points now. Then each pulse divides the spread by about the same number. No pulse of coherent light tells more than $\\tfrac12\\,\\log_2(1 + 4\\alpha^2)$ bits. From a hundred mixed atoms it takes about 5 such pulses at $\\alpha = 3$, and equal ones have not got there after 200. An exact Fock state needs more than any finite number: two neighbours always stay in doubt by at least the overlap of their light.", "measurement/#the-fastest-way-to-a-fock-state"],
    ["What Optimise does", "**Optimise** sets the strength and the angle of the next pulse, once, to those that tell the most about $P(J_z)$ as that pulse will find it. It sends nothing, and you can go on from there by hand. Pulses that have been sent stay as they were, so from then on a changed setting counts from the next pulse. For atoms in one Gaussian crowd this is also the pulse whose readings go with $J_z$ the closest: weaker ones are mostly the noise of the light, and stronger ones fold over. It takes the light as you have set it. An exchange and a count of photons have no such best pulse. “The most telling” under Detector picks anew before every pulse instead.", "measurement/#one-pulse-at-a-time"],
    ["Dicke states", "The states with a definite $J_z = m$, so with a definite number of atoms on each side, are the Dicke states $|m\\rangle$ of the spin. Under Plots, the density matrix $\\rho_{mm'}$ between them can take the place of the ball. Its diagonal is $P(J_z)$. What lies off it is the coherence between two splits, with hue for its phase. A mixture has the diagonal only. The panel then also writes a pure state out as a sum of Dicke states.", "measurement/#the-atoms-and-the-light"],
    ["Four ways to entangle", "With $-\\lambda J_z b^{\\dagger}b$ the light's phase turns by φ times $J_z$, with $\\varphi = \\lambda t$. The push $-\\lambda J_z x$ moves the light along $y$ instead, by φ times $J_z$, however strong it is. With $J_x$ in place of $J_z$ the light reads the coherence between the wells. All three leave what they read alone. Two weak readings still differ, by the noise of the light, but atoms that are down to one split stay there. The exchange $\\lambda(J_+b + J_-b^{\\dagger})$ does not: a photon that is taken in moves an atom to the left, and one that is given out moves one to the right.", "measurement/#four-ways-to-entangle"],
    ["What a push and an exchange are", "A push is what a phase shift does to a bright beam. Seen beside its bright mean α, $b^{\\dagger}b$ is $\\alpha^2 + \\sqrt{2}\\,\\alpha x$ and a small rest, so $-\\lambda J_z b^{\\dagger}b$ is a push by $\\sqrt{2}\\,\\alpha\\lambda J_z$ along $y$, and $J_z x$ is what a force that goes with $J_z$ looks like. An exchange is absorption and emission. With all atoms on the right it is a beam splitter between light and atoms, and at $\\sqrt{N}\\,\\varphi = \\pi/2$ the two have traded places. With all on the left, each photon that comes out makes the next more likely, as at the start of a superradiant flash.", "measurement/#what-the-push-and-the-exchange-are-physically"],
    ["Before, entangled, measured", "Each ball and each map shows one of the two with the other left out. Entangled, each has lost the fringes that the other could tell apart. A reading of $y$ brings atoms that were pure back to one pure state, and leaves mixed ones purer on average. It leaves the light as $|y\\rangle$, which is a line: sharp in $y$ and anywhere in $x$. A real photodiode takes the light in, and a fresh pulse comes next."],
    ["The map of readings", "Each column is one split of the atoms, and brightness is the chance to have both that split and that reading. Its shadow to the right is the distribution of readings. The one above is that of $J_z$, grey before the reading and blue after it. A reading cuts the map along a line, and what lies on the line is what the atoms are left with. The dashed line is what a weak pulse would do, $y = \\langle y\\rangle_0 + \\mathrm{slope} \\times J_z$, and turns a reading into an estimate of $J_z$.", "measurement/#one-reading"],
    ["Mean light shift", "A pulse with a mean of $\\bar n$ photons turns the atoms by $\\bar n\\varphi$ about the axis, whatever is read. Taken out, only what the reading and the noise of the light do is left. The readings are the same either way."],
    ["Tunnelling and repulsion", "With Motion on, $H = \\chi(n_L^2 + n_R^2)/2 + K(a_L^{\\dagger}a_R + a_R^{\\dagger}a_L)$, the Bose–Hubbard model of two modes. For $N$ atoms that is $\\chi J_z^2 + \\Omega J_x$ with $\\Omega = 2K$, up to a constant. Tunnelling turns the ball about $x$. Repulsion turns the phase between the wells faster the more uneven the split is. Both can be ramped over the run, or changed by hand as it goes on if a changed setting counts from the next pulse. Tunnelling changes $J_z$ between readings, so one straight line through all of them is no estimate of it any more. The state, the limit and Kalman's filter follow the motion.", "measurement/#atoms-that-tunnel-and-repel"],
    ["What purifies the atoms", "$\\mathrm{Tr} \\rho^2$ is 1 for a pure state and $1/(N + 1)$ for the fully mixed one. A reading tells which splits are likely, so on average it makes a mixture purer, and atoms in one split are pure. Pure atoms stay pure while all of the light is detected. Light that is lost takes the phase between the splits with it: $d\\langle\\mathrm{Tr}\\,\\rho^2\\rangle/dt = 4\\eta\\kappa\\,\\mathrm{Tr}(\\rho \\delta J \\rho \\delta J) - (1 - \\eta)\\kappa\\,\\sum (m - m')^2|\\rho_{mm'}|^2$. The first part is what is learnt and the second what is lost.", "measurement/#mixed-atoms-become-pure"],
    ["The same luck", "A change of a setting goes over the same pulses once more with the same random numbers. So what changes is what the setting does. Or let it count from the next pulse: then what has been read, and the state that it left, stay as they are. Start again draws new ones, and a seed can be set in the advanced part."],
    ["Continuously", "The strength $\\kappa T$ of a whole run is shared out evenly over many pulses. Every pulse is worked out without approximation, and from the same photocurrent $dY$ the lab also works out the continuous limit, $d\\rho = \\kappa\\mathcal{D}[J]\\rho\\,dt + \\sqrt{\\eta\\kappa} (J\\rho + \\rho J - 2\\langle J\\rangle\\rho)\\,dW$. The thin line is the current of single pulses, $dY/dt$, and the thick one its mean over a twenty-fifth of the run.", "measurement/#many-weak-pulses"],
    ["What “the limit” is", "Make the pulses ever weaker and ever more, and leave the strength $\\kappa T$ of the whole run as it is. Each pulse then does next to nothing. Only their sum counts, and by the central limit theorem that is Gaussian, so of each reading only the mean and the variance are left. The jumps of the state become a random walk, which is the equation above. The lab draws this limit beside the exact pulses, for the same readings.", "measurement/#many-weak-pulses"],
    ["Light that is not Gaussian", "Light is Gaussian if its Wigner function is: vacuum, coherent and squeezed light. Then all that a reading can tell is in its mean and its variance. Light with a definite number of photons, or in a cat state, has rings or fringes that go below zero, and dark lines in its readings. A reading near a dark line all but rules out some of the splits. For $n$ photons and a push the shape tells $(2n + 1)^2$ times as much as the mean does. The limit goes by the mean alone, so it misses that. Try “Light that is never Gaussian”.", "measurement/#when-the-limit-breaks"],
    ["Three estimates", "The state gives $\\langle J_z\\rangle$ with all that is known. The linear fit takes the slope of the integrated current and knows nothing of how the atoms started: with $Y$ the integral of the current $I$, it is $Y/(2\\sqrt{\\eta\\kappa} t)$. Kalman's filter starts from a Gaussian guess with the right mean and spread, and gets sharper with each reading. The band is its uncertainty. It is the best that can be done if everything is Gaussian, and it does not know that $J_z$ comes in whole steps.", "measurement/#many-weak-pulses"],
    ["When the limit breaks", "The limit takes two things for granted: that a reading goes up with $J_z$ along a straight line, and that the noise about it is the same Gaussian for each. The chart of one pulse shows both. A strong pulse bends away from the line, since its phase goes round a circle. For coherent light the error over a run stays small while $(\\kappa T)^{3/2} m^3/3$ is small against the number of all photons in it, for the largest $J_z = m$ that counts.", "measurement/#when-the-limit-breaks"],
    ["How it is worked out", "The light is a wave along the axis that is read, in steps of 0.05 and with no cutoff in photon number. Only the exchange needs number states, and takes enough of them to leave out less than 10⁻⁹. The checks against other programs and proofs are in the guide.", "measurement/#how-it-is-worked-out"],
  ],
});

/** Sets the strength and the angle of the next pulse, once, to those that tell the most about the atoms as it will find them, and says what it has set. */
export function optimise(view) {
  const { frame, params } = view.shown;
  const best = optimised(frame, params);
  if (!best) return "No pulse of this light tells anything about the atoms, whatever its strength and its angle.";
  view.set(best.settings);
  const { phase, angle } = best.settings;
  return `Next pulse: strength ${short(phase)}, read at ${degrees(angle)}. It tells about ${two(best.bits)} bits.`;
}
/** What has been read so far, as a table: every pulse with what was known after it. Another run from the same settings would read something else. */
export function observed(f) {
  const rows = f.mode === "pulses"
    ? [["pulse", "reading", "mean", "spread", f.moves ? "own estimate" : "linear fit", "purity", "correlation"], ...f.record.map((r, i) => [i + 1, r.reading, r.mean, r.spread, f.fits?.[i], r.is.purity, r.correlation])]
    : [["t/T", "current", "average", "mean", "mean in the limit", f.moved ? "average of the current" : "linear fit", "Kalman", "Kalman spread", "purity"],
      ...Array.from({ length: f.k }, (_, i) => [(i + 1) / f.pulses, ...["current", "smooth", "exact", "limit", "fit", "kalman", "kalmanSpread", "purity"].map((name) => f.lines[name][i])])];
  return rows.map((row) => row.map((v) => (typeof v === "number" ? (Number.isFinite(v) ? String(+v.toPrecision(9)) : "") : v ?? "")).join(",")).join("\n").concat("\n");
}

/** A button that saves that table, beside the other things to save, and a line for screen readers that says what a pulse has read. */
function record(view, box) {
  Object.assign(box.style, { position: "absolute", width: "1px", height: "1px", overflow: "hidden", clipPath: "inset(50%)" });
  box.setAttribute("role", "status");
  const save = Object.assign(document.createElement("button"), { type: "button", textContent: "Save what was read (CSV)" });
  save.addEventListener("click", () => {
    const link = Object.assign(document.createElement("a"), { href: URL.createObjectURL(new Blob([observed(view.shown.frame)], { type: "text/csv" })), download: "qmkit-quantum-measurement-record.csv" });
    link.click();
    setTimeout(() => URL.revokeObjectURL(link.href), 1000);
  });
  box.closest(".beside")?.querySelector("details.saving")?.append(save);
  let said = 0;
  const show = () => {
    const { frame: f } = view.shown;
    const p = { ...view.shown.params, ...f.used };
    const count = f.mode === "pulses" ? f.record.length : f.k;
    save.disabled = !count;
    if (count === said) return;
    if (f.mode === "pulses" && p.sending === "single" && count > said) {
      const { reading, mean, spread } = f.record.at(-1);
      box.textContent = `Pulse ${count} read ${signed(reading, p.detector === "count" ? 0 : 2)}. ${spinOf(p)} is now ${signed(mean, 2)}, give or take ${two(spread)}.`;
    } else box.textContent = "";
    said = count;
  };
  if (view.shown) show();
  view.on("frame", show);
}

/** Numbers, and null for what there is none of. */
const finite = (list) => Object.fromEntries(Object.entries(list).map(([name, v]) => [name, Number.isFinite(v) ? v : null]));

/** Either kind of run, with what the lab asks of a simulation. A switch between the two starts the other from the beginning. */
class Run {
  constructor(p, more) {
    this.kind = p.runMode;
    this.of = pulsed(p) ? new Pulses(p, more) : new Current(p, more);
  }
  get t() {
    return this.of.t;
  }
  get end() {
    return this.of.end;
  }
  set(p) {
    return p.runMode === this.kind && this.of.set(p);
  }
  seek(t) {
    this.of.seek(t);
  }
  advance(by) {
    this.of.advance(by);
  }
  send() {
    this.of.send?.();
  }
  frame() {
    return this.of.frame();
  }
}

function tell(f, given) {
  const p = { ...given, ...f.used };
  const spin = spinOf(p) === "Jx" ? "J_x" : "J_z";
  const J = `$\\langle ${spin}\\rangle$`;
  if (f.mode === "continuous") {
    const k = f.k - 1;
    const now = k < 0 ? f.start.mean : f.lines.exact[k];
    const bend = f.edge * f.phase;
    const turning = p.interaction !== "push";
    return {
      story: broken(f, p, turning ? bend : 0),
      figure: [`${(100 * f.like).toFixed(f.like > 0.995 && f.like < 0.99995 ? 2 : f.like > 0.99995 ? 0 : 1)}%`, "overlap of the exact state with the limit"],
      rows: [
        [`${J} exact`, signed(now, 2)],
        [`${J} in the limit`, signed(k < 0 ? f.start.mean : f.lines.limit[k], 2)],
        [f.moved ? "Average current" : "Linear fit", k < 0 || !Number.isFinite(f.lines.fit[k]) ? "no signal" : signed(f.lines.fit[k], 2)],
        ["Kalman", k < 0 ? "–" : `${signed(f.lines.kalman[k], 2)} ± ${two(f.lines.kalmanSpread[k])}`],
        ["φ of a pulse", short(f.phase)],
        [turning ? `Phase at $${spin} = ${signed(f.edge, 1)}$` : `Push at $${spin} = ${signed(f.edge, 1)}$`, turning ? degrees((bend * 180) / Math.PI) : two(bend)],
        ["Pulse resolves", Number.isFinite(f.resolves) ? `±${f.resolves < 9.95 ? two(f.resolves) : Math.round(f.resolves)}` : "nothing"],
        ["Light read, $\\eta$", `${Math.round(100 * f.share)}%`],
        ...(f.pure ? [] : [["Purity $\\mathrm{Tr} \\rho^2$", f.purity.toFixed(3)]]),
        ...(p.atomsAs === "dicke" ? [["In Dicke states", ket(f.dicke[0]) ?? "a mixture"]] : []),
      ],
    };
  }
  const { last, before, coupled, record } = f;
  return {
    story: said(f, p),
    figure: [last ? signed(last.reading, p.detector === "count" ? 0 : 2) : "–", last ? `reading of pulse ${record.length}` : f.ahead ? "next pulse, not sent yet" : f.sent ? "on its way" : "no pulse sent yet"],
    rows: [
      [`${J} before`, `${signed(before.mean, 2)} ± ${two(before.spread)}`],
      [nondemolition(p) ? `${J} after` : `${J} entangled`, nondemolition(p) ? (last ? `${signed(last.mean, 2)} ± ${two(last.spread)}` : "–") : `${signed(coupled.mean, 2)} ± ${two(coupled.spread)}`],
      ["Pulse resolves", Number.isFinite(f.resolves) ? `±${f.resolves < 9.95 ? two(f.resolves) : Math.round(f.resolves)}` : p.coupling === "swap" ? "–" : "nothing"],
      ...(f.tuned ? [["Strength, angle", `${short(p.phase)}, ${degrees(p.angle)}`]] : []),
      [plainly(f, p) ? "$J_\\mathrm{est} = y/(\\sqrt{2}\\,\\alpha\\varphi)$" : "Estimate $J_\\mathrm{est}$", last && f.line ? `${signed(f.here.guess, 2)} ± ${two(f.here.noise)}` : "–"],
      ...(last && f.line && f.curve ? [["Fits the mean of", spread(fitting(f), f.here.guess)]] : []),
      ...(f.moves ? [] : [["Linear fit", f.fits?.length && Number.isFinite(f.fits.at(-1)) ? signed(f.fits.at(-1), 2) : "–"]]),
      ["Correlation", f.line ? two(Math.abs(f.here.correlation)) : "–"],
      ["Tells, on average", Number.isFinite(f.bits) ? `${two(f.bits)} bits` : "–"],
      ["Entangled purity", f.purity.toFixed(3)],
      ...(p.atomsAs === "dicke" ? [["In Dicke states", ket(f.dicke[last ? 2 : 0]) ?? "a mixture"]] : []),
      ...(f.start < 1 - 1e-9 ? [["Purity after", last ? f.here.is.purity.toFixed(3) : "–"]] : []),
      ["Pulses", `${record.length} of ${f.train}`],
    ],
  };
}
/** Whether an estimate is y/(√2 αφ) and nothing else. */
const plainly = (f, p) => p.probe === "coherent" && p.coupling !== "push" && p.coupling !== "swap" && p.detector === "quadrature" && p.angle === 90 && !f.here.about;
/** A pure state as a sum of Dicke states $|m\\rangle$, the largest parts first, with the largest one's phase as zero. Null for a mixture. */
export function ket({ n, re, im }, parts = 4) {
  let square = 0;
  for (let i = 0; i < re.length; i++) square += re[i] ** 2 + im[i] ** 2;
  if (square < 1 - 1e-6) return null;
  const by = Array.from({ length: n }, (_, k) => k).sort((a, b) => re[b * (n + 1)] - re[a * (n + 1)]);
  const [first] = by;
  const there = by.filter((k) => re[k * (n + 1)] > 5e-4);
  const words = there.slice(0, parts).map((k) => {
    const [x, y] = [re[k * n + first], im[k * n + first]].map((v) => v / Math.sqrt(re[first * (n + 1)]));
    const turn = Math.round((Math.atan2(y, x) * 180) / Math.PI);
    return `${two(Math.hypot(x, y))}${turn % 360 ? ` e^(${signed(turn, 0)}°i)` : ""} |${signed((n - 1) / 2 - k, n % 2 ? 0 : 1)}⟩`;
  });
  return words.join(" + ") + (there.length > parts ? " + …" : "");
}
/** The values of m that a reading fits, the nearest to its estimate first. */
/** The splits that a reading fits, those with atoms first. */
function spread(all, guess) {
  if (!all.length) return "no split";
  const held = all.filter((one) => one.held);
  const names = (held.length ? held : all).map(({ m }) => m).sort((a, b) => Math.abs(a - guess) - Math.abs(b - guess)).slice(0, 3).map((m) => signed(m, 1)).join(" or ");
  if (!held.length) return `${names}, no atoms there`;
  return all.length > held.length ? `${names}, and ${all.length - held.length} without atoms` : names;
}
/** The next pulse, before it is sent. */
function coming({ next, bits, before }, p) {
  const start = `This is the next pulse, before it is sent. `;
  if (!Number.isFinite(bits)) return `${start}The picture shows what it will do to the atoms with these settings.`;
  if (before.spread < 0.06) return `${start}The atoms are at one split already, so it can tell nothing new, however strong it is.`;
  if (!next.line) return `${start}With these settings the mean reading does not move with the atoms, and it tells ${two(bits)} bits.`;
  const r = Math.abs(next.correlation);
  const off = p.phase * before.mean - ((p.angle - 90) * Math.PI) / 180; // how far the middle of the light is from the place where the mean reading is steepest
  const folds = p.coupling !== "push" && Math.abs(off - Math.PI * Math.round(off / Math.PI)) + 2 * p.phase * before.spread > Math.PI / 2 && p.tune !== "best";
  return `${start}Its estimate will be off by ±${two(next.noise)} against ±${two(before.spread)} of the atoms, a correlation of ${two(r)}, and it tells ${two(bits)} bits on average. ${folds ? "The light turns past 90° for some of the splits, so one reading will fit more than one." : r < 0.3 ? "Most of that is the light's noise. Make it stronger." : r > 0.8 ? "The state will follow the reading most of the way." : "The state will follow the reading a part of the way."}`;
}
function said(f, p) {
  const { last, before } = f;
  if (f.waiting) return "The changed setting counts from the next pulse. What has been read, and the state that it left, stay as they are.";
  if (f.ahead) return coming(f, p);
  if (p.coupling === "swap") return last ? "Photons went in and out of the atoms, and each moved one of them between the wells. So the light has changed what it was to read, and the next pulse finds something else." : "Here light and atoms trade: a photon that is taken in moves an atom to the left, and one that is given out moves one to the right. Jz does not survive that.";
  if (p.detector === "count" && p.coupling !== "push") return "A phase shift leaves the photon number alone, so counting photons says nothing about the atoms. It does say by how much the light has turned them.";
  if (!f.line) return p.probe === "fock" ? "A Fock state has no phase, so a shift of its phase cannot be seen. The reading says nothing, and the light only turns the atoms." : "At this angle the mean of the reading does not move with the atoms, so the straight line lies flat. What the reading tells, if anything, is in its shape.";
  const edge = p.phase * Math.min(p.count / 2, Math.abs(before.mean) + 3 * before.spread); // as far round as the light goes for splits that count
  if (f.tuned && last) {
    const how = `Strength ${short(p.phase)}, read at ${degrees(p.angle)}: that tells about ${two(f.bits)} bits, which is the most for this light or not far from it.`;
    return last.spread < 0.06 ? `${how} One split is left. In whole steps of $J_z$ a pulse need not get stronger without end: it is enough to tell neighbours apart.` : `${how} The atoms went from ±${two(before.spread)} to ±${two(last.spread)}. The narrower they are, the stronger the next pulse has to be.`;
  }
  if (!last && before.spread < 0.06) return "The atoms are at one split, a Fock state. The pulse gets one phase for all of them, so it can only confirm where they are.";
  if (!last && f.purity > 0.98 && edge > 1.6) return "The phase has folded over: the light has come back to one place for all the splits that the atoms are at. So light and atoms are not entangled, and no reading of this pulse can tell the splits apart.";
  if (!last) return f.purity > 0.98 ? "The pulse hardly notices the atoms: the map of readings is nearly level. Make it stronger, or send many." : "The pulse has met the atoms, and each split of them moved the light by its own amount. With the light left out, the ball has lost what the light could tell apart. Send the pulse to read it.";
  if (p.coupling !== "push" && edge > Math.PI / 2 && before.spread > 1 && f.curve?.solve(last.reading).length > 1) {
    const there = f.curve.solve(last.reading).filter((m) => f.chances[1][Math.round(p.count / 2 - m)] > 0.02);
    return there.length > 1 ? "The phase goes so far round that different splits give the same reading. The atoms are left in several places at once." : "The phase goes so far round that this reading fits more than one split. The atoms were hardly ever at the others, so the state still knows which. The reading alone does not.";
  }
  if (p.panel === "widths") return last.spread < 0.3 ? "The atoms are close to one split. The estimates are as wide as ever, because that is the noise of the light. They have next to nothing to do with the atoms any more, so a reading hardly moves the state." : f.here.correlation ** 2 > 0.3 ? "The reading and the atoms go together closely. So the state moves a good part of the way to what the reading says, and gets as much sharper." : "Most of the width of the estimates is the light's own noise. The reading goes only a little with the atoms, so it moves the state a little and narrows it a little.";
  if (f.moves && f.pulse) return `Between the pulses the atoms ${spinOf(p) === "Jx" ? "repel" : "tunnel"}, so each reading finds another ${spinOf(p)}. The state follows: it moves on by itself, and each reading corrects it. A straight line through all readings would mean nothing here.`;
  if (f.start < 1 - 1e-9 && last.spread >= 0.06) return `The atoms started as a mixture. Each reading makes some splits unlikely, and what is left is purer: $\\mathrm{Tr} \\rho^2$ was ${f.start.toFixed(2)} and is ${f.here.is.purity.toFixed(2)}.`;
  if (last.spread < 0.06) return "The atoms are down to one split, a Fock state, and stay there, whatever further pulses read.";
  if (last.spread < 0.75 * before.spread) return "The reading has picked out the part of the ball that agrees with it. The spin along the axis is sharper than before, and its phase round the equator less so.";
  if (f.resolves < 1) return "The atoms were already about as sharp as one pulse can tell, so this reading mostly confirms what was known.";
  return "This pulse was weak, so the reading is mostly noise and the state moved only a little. More pulses add up.";
}
/** Whether repulsion keeps coherent atoms on the side where they started: by their energy, they cannot get to where the wells are even. That holds for many atoms, hardly watched, under one H from the start on, so the run itself must have stayed there too. */
function stuck({ motion, changes, lines, k }, p) {
  if (!motion?.chi || p.preparation !== "spin" || p.course === "ramp" || changes.length) return false;
  if (lines.exact.subarray(0, k).some((m) => m * Math.cos((p.tilt * Math.PI) / 180) <= 0)) return false;
  const [polar, azimuth] = [p.tilt, p.azimuth].map((a) => (a * Math.PI) / 180);
  const energy = (motion.chi * p.count * Math.cos(polar) ** 2) / 2 + motion.omega * Math.sin(polar) * Math.cos(azimuth); // of each atom, times 2
  return Math.sign(motion.chi) * energy > Math.abs(motion.omega);
}
function broken(f, p, bend) {
  if (f.waiting) return "The run is over, so the changed setting has no pulse left to count for. Start again to see what it does.";
  if (!f.u[0]) return p.probe === "fock" && p.interaction !== "push" ? "A Fock state has no phase to shift, so the current is noise and nothing is learnt." : "The mean of the current does not depend on the atoms here. The limit sees only noise, while the coherences between the splits fade.";
  if (["fock", "cat"].includes(p.probe)) return "The noise of this light is not Gaussian, as the chart of one pulse shows. The limit goes by the mean of the current alone, and misses what the shape of the noise tells. More and weaker pulses do not change that.";
  if (f.like > 0.97 && f.k && f.moves && spinOf(p) === "Jz" && stuck(f, p)) return "Repulsion makes the phase between the wells run away before the atoms can tunnel, so they stay mostly on one side. It also bends the patch on the ball out of shape. Kalman's filter takes it for a round one, and falls behind.";
  if (f.like > 0.97 && f.k && f.moves) return `The atoms ${spinOf(p) === "Jx" ? "repel" : "tunnel"} while they are watched. The state swings on by itself, and the current keeps correcting it. The dashed line is only the average of the current, for there is no one ${spinOf(p)} to fit.`;
  if (f.like > 0.97 && f.k && !f.pure) return p.efficiency < 1 ? "Part of the light is lost, and with it some of what it learnt. The phase between the splits fades, so the atoms are less pure at first. Once they settle on one split there is no phase left to lose, and they are pure again." : "What the current tells makes the mixture purer. When the atoms have settled on one split, they are in a pure state.";
  if (f.like > 0.97) return f.k < 1 ? "Many weak pulses are about to go through. Each alone says next to nothing about the atoms." : "Each pulse is weak, and the two descriptions agree. The state wanders with the current and settles on one split of the atoms.";
  if (bend > 1.2) return "The limit has broken. A pulse this strong turns the light far round its circle, so the reading bends away from the straight line that the limit goes by.";
  if (p.probe === "squeezed" && p.interaction !== "push") return "Squeezed light has photon noise that a quadrature does not show, so part of what happens to the atoms is missing from the limit. A push reads squeezed light without that.";
  return "The two descriptions are drifting apart. The error of each pulse is small, but it is the same each time and adds up. Share the strength out over more pulses, or make them brighter.";
}
