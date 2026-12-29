// Atoms in a double well, read by light: one pulse at a time, each of them exact, or so many weak pulses that they make a photocurrent. demos/parts/meter.js has the
// physics, demos/parts/meter-run.js what goes on here, demos/parts/meter-view.js the picture, and docs/measurement.md derives it all.

import { STORY, choice, define, range } from "./kit/define.js";
import { signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { axisOf, nondemolition, strongest } from "./parts/meter.js";
import { Current, Pulses, TRAIN } from "./parts/meter-run.js";
import { draw } from "./parts/meter-view.js";

const pulsed = (p) => p.runMode === "pulses";
const flowing = (p) => !pulsed(p);
const degrees = (v) => `${Math.round(v)}°`;
const short = (v) => (v < 0.0995 ? v.toFixed(v < 0.00995 ? 4 : 3) : v.toFixed(2));
const two = (v) => v.toFixed(2);
const homodyne = (p) => flowing(p) || p.detector === "quadrature";
const spinOf = (p) => (axisOf({ coupling: pulsed(p) ? p.coupling : p.interaction }) === "x" ? "Jx" : "Jz");

/** What every preset starts from, so that none keeps what the one before it had set. */
const PLAIN = {
  runMode: "pulses", count: 10, preparation: "spin", tilt: 90, azimuth: 0, relative: 0, left: 5, probe: "coherent", amplitude: 2, photons: 1, sign: "even", squeeze: 0.7,
  coupling: "phase", interaction: "phase", shift: "cancel", phase: 0.15, detector: "quadrature", angle: 90, sending: "single", rate: 2, pulses: 1000, efficiency: 1,
};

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
  groups: [["atoms", "Atoms"], ["light", "Light"], ["meet", "Coupling"], ["read", "Detector"]],
  params: {
    runMode: choice("Measure", [["pulses", "One pulse at a time"], ["continuous", "Continuously"]], "pulses"),
    // what a hand turns most stands above the groups
    phase: range("Strength of a pulse, φ = λt", [0.001, 1.6, 0.001], PLAIN.phase, { log: true, when: pulsed, text: short, limits: (p) => [0.001, strongest(p)] }),
    rate: range("Strength of the whole run, κT", [0.001, 30, 0.001], PLAIN.rate, { log: true, when: flowing, text: short }),
    pulses: range("Shared out over", [4, 2000, 1], PLAIN.pulses, { log: true, whole: true, when: flowing, text: (v) => `${v} pulses` }),

    count: range("Atoms", [1, 100, 1], PLAIN.count, { group: "atoms", whole: true }),
    preparation: choice("They start as", [["spin", "Coherent"], ["number", "Fock"], ["noon", "NOON"], ["cat", "Cat"]], PLAIN.preparation, {
      group: "atoms", brings: (v) => ({ tilt: v === "cat" ? 40 : 90, relative: 0 }),
    }),
    left: range("On the left", [0, 100, 1], PLAIN.left, { group: "atoms", whole: true, limits: (p) => [0, p.count], when: (p) => p.preparation === "number", text: (v, p) => `${v}, so Jz = ${signed(v - p.count / 2, p.count % 2)}` }),
    tilt: range((p) => (p.preparation === "cat" ? "Polar angle, θ and 180° − θ" : "Polar angle θ"), [0, 180, 5], PLAIN.tilt, { group: "atoms", text: degrees, when: (p) => ["spin", "cat"].includes(p.preparation) }),
    azimuth: range("Phase between the wells", [-180, 180, 5], PLAIN.azimuth, { group: "atoms", text: degrees, when: (p) => ["spin", "cat"].includes(p.preparation) }),
    relative: range("Phase of the superposition", [0, 360, 15], PLAIN.relative, { group: "atoms", text: degrees, when: (p) => ["noon", "cat"].includes(p.preparation) }),

    probe: choice("Each pulse starts as", [["coherent", "Coherent"], ["squeezed", "Squeezed"], ["cat", "Cat"], ["fock", "Fock"]], PLAIN.probe, { group: "light" }),
    amplitude: range("Amplitude α", [0, 6, 0.1], PLAIN.amplitude, { group: "light", when: (p) => p.probe !== "fock", limits: (p) => [p.probe === "cat" ? 0.4 : 0, 6], text: (v) => `${v.toFixed(1)}, α² = ${(v * v).toFixed(1)}` }),
    photons: range("Photons", [0, 20, 1], PLAIN.photons, { group: "light", whole: true, when: (p) => p.probe === "fock" }),
    squeeze: range("Squeezing r", [-1.2, 1.2, 0.05], PLAIN.squeeze, { group: "light", when: (p) => p.probe === "squeezed", text: (v) => `${signed(v, 2)}, ${Math.abs(v) < 0.02 ? "none" : v > 0 ? "x sharper" : "y sharper"}` }),
    sign: choice("Its two halves", [["even", "|α⟩ + |−α⟩"], ["odd", "|α⟩ − |−α⟩"], ["split", "|α⟩ + i|−α⟩"]], PLAIN.sign, { group: "light", when: (p) => p.probe === "cat" }),

    coupling: choice("Entangle by", [["phase", "H = −λ Jz b†b, phase shift"], ["push", "H = −λ Jz x, push"], ["across", "H = −λ Jx b†b, phase shift by Jx"], ["swap", "H = λ (J₊b + J₋b†), exchange"]], PLAIN.coupling, { group: "meet", when: pulsed }),
    interaction: choice("Entangle by", [["phase", "H = −λ Jz b†b, phase shift"], ["push", "H = −λ Jz x, push"], ["across", "H = −λ Jx b†b, phase shift by Jx"]], PLAIN.interaction, { group: "meet", when: flowing }),
    shift: choice("Mean light shift of the atoms", [["cancel", "Taken out"], ["keep", "Left in"]], PLAIN.shift, { group: "meet" }),

    detector: choice("Read", [["quadrature", "A quadrature"], ["count", "The photon number"]], PLAIN.detector, { group: "read", when: pulsed }),
    angle: range("Quadrature x cos ϑ + y sin ϑ, at ϑ =", [0, 180, 5], PLAIN.angle, { group: "read", when: homodyne, text: (v) => (v === 90 ? "90°, y" : v === 0 ? "0°, x" : degrees(v)) }),
    sending: choice("Send", [["single", "A pulse at each press"], ["train", "One after the other"]], PLAIN.sending, { group: "read", when: pulsed }),
    efficiency: range("Light that is detected, η", [0.05, 1, 0.05], PLAIN.efficiency, { group: "read", when: flowing, text: (v) => `${Math.round(100 * v)}%` }),
  },
  presets: {
    "Squeeze a spin by looking": { ...PLAIN, count: 40, amplitude: 3, phase: 0.05 },
    "Which well? A NOON state": { ...PLAIN, preparation: "noon", count: 6, phase: 0.4 },
    "Fade a cat of atoms": { ...PLAIN, preparation: "cat", count: 30, tilt: 40, phase: 0.05, amplitude: 3 },
    "One photon turns and tells nothing": { ...PLAIN, probe: "fock", photons: 1, shift: "keep", phase: 0.8 },
    "Too strong: the phase folds over": { ...PLAIN, preparation: "noon", count: 8, phase: 0.785 },
    "Push instead, with squeezed light": { ...PLAIN, coupling: "push", probe: "squeezed", amplitude: 0, squeeze: -1, phase: 0.5 },
    "Atoms that trade places with photons": { ...PLAIN, coupling: "swap", preparation: "number", left: 10, probe: "coherent", amplitude: 0, phase: 0.4, detector: "count" },
    "Watch a collapse": { ...PLAIN, runMode: "continuous" },
    "Too few pulses for the limit": { ...PLAIN, runMode: "continuous", rate: 6, pulses: 12 },
    "Light that is never Gaussian": { ...PLAIN, runMode: "continuous", interaction: "push", probe: "fock", photons: 2 },
    "A hundred atoms, hardly watched": { ...PLAIN, runMode: "continuous", count: 100, rate: 0.1, pulses: 2000, amplitude: 3 },
  },
  chapters: {
    "Pulse by pulse": ["Squeeze a spin by looking", "Which well? A NOON state", "Fade a cat of atoms", "One photon turns and tells nothing", "Too strong: the phase folds over", "Push instead, with squeezed light", "Atoms that trade places with photons"],
    Continuously: ["Watch a collapse", "Too few pulses for the limit", "Light that is never Gaussian", "A hundred atoms, hardly watched"],
  },
  clock: { unit: "pulses", pace: (p) => (pulsed(p) ? (p.sending === "train" ? 0.8 : 1.1) : 1 / 14), step: 1, rest: null },
  still: 3,
  thumb: { params: { ...PLAIN, sending: "train", count: 20, phase: 0.08 }, from: 0, to: 5, width: 900 },
  simulate: (p, more) => new Run(p, more),
  buttons: [{ label: "Send a pulse", act: "send", main: true, play: true, when: (p) => pulsed(p) && p.sending === "single" }],
  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: 0.6, pitch: 0.32 }), low: -1.4, high: 1.4,
      label: "The Wigner function of the atoms on a ball, over that of the light in its plane: before a pulse, once the two are entangled, and after the reading. Beside them, how the reading goes with the split of the atoms, and the record so far. Drag to turn the balls.",
    }),
  },
  tools: record,
  readings: (f, p) => finite(f.mode === "pulses"
    ? { pulses: f.record.length, reading: f.last?.reading, mean: f.read ? f.last.mean : f.before.mean, spread: f.read ? f.last.spread : f.before.spread, fit: f.fits?.at(-1), purity: f.purity, resolves: f.resolves, turn: f.turn }
    : { pulses: f.k, mean: f.k ? f.lines.exact[f.k - 1] : f.start.mean, limit: f.k ? f.lines.limit[f.k - 1] : f.start.mean, fit: f.k ? f.lines.fit[f.k - 1] : null, kalman: f.k ? f.lines.kalman[f.k - 1] : f.start.mean, like: f.like, phase: f.phase, resolves: f.resolves, read: f.share, purity: f.purity }),
  words: [
    STORY,
    "Red is where a Wigner function is above zero and blue where it is below. Drag a ball to turn them all. The dot inside is where the spin points on average.",
  ],
  tell,
  notes: [
    ["The atoms", "N atoms share two wells, so they are one spin of length N/2. Its top is all of them on the left and its bottom all on the right: Jz = (n_L − n_R)/2. Its equator has them evenly split, and the angle there is the phase between the wells. Nothing happens to the atoms between pulses: they neither tunnel nor push each other."],
    ["Four ways to entangle", "With −λ Jz b†b the light's phase turns by φ times Jz, with φ = λt. The push −λ Jz x moves the light along y instead, by φ times Jz, however strong it is. With Jx in place of Jz the light reads the coherence between the wells. All three leave what they read alone. Two weak readings still differ, by the noise of the light, but atoms that are down to one split stay there. The exchange λ(J₊b + J₋b†) does not: a photon that is taken in moves an atom to the left, and one that is given out moves one to the right."],
    ["Before, entangled, measured", "Each ball and each map shows one of the two with the other left out. Entangled, each has lost the fringes that the other could tell apart. A reading of y leaves the atoms in one pure state again. It leaves the light as |y⟩, which is a line: sharp in y and anywhere in x. A real photodiode takes the light in, and a fresh pulse comes next."],
    ["The map of readings", "Each column is one split of the atoms, and brightness is the chance to have both that split and that reading. Its shadow to the right is the distribution of readings. The one above is that of Jz, grey before the reading and blue after it. A reading cuts the map along a line, and what lies on the line is what the atoms are left with. The dashed line is what a weak pulse would do, y = ⟨y⟩₀ + slope × Jz, and turns a reading into an estimate of Jz."],
    ["Mean light shift", "A pulse with a mean of n̄ photons turns the atoms by n̄φ about the axis, whatever is read. Taken out, only what the reading and the noise of the light do is left. The readings are the same either way."],
    ["The same luck", "A change of a setting goes over the same pulses once more with the same random numbers. So what changes is what the setting does. Start again draws new ones, and a seed can be set in the advanced part."],
    ["Continuously", "The strength κT of a whole run is shared out evenly over many pulses. Every pulse is worked out without approximation, and from the same photocurrent dY the lab also works out the continuous limit, dρ = κ𝒟[J]ρ dt + √(ηκ) (Jρ + ρJ − 2⟨J⟩ρ) dW. The thin line is the current of single pulses, dY/dt, and the thick one its mean over a twenty-fifth of the run."],
    ["Three estimates", "The state gives ⟨Jz⟩ with all that is known. The linear fit takes the slope of the integrated current and knows nothing of how the atoms started. Kalman's filter starts from a Gaussian guess with the right mean and spread, and gets sharper with each reading. The band is its uncertainty. It is the best that can be done if everything is Gaussian, and it does not know that Jz comes in whole steps."],
    ["When the limit breaks", "The limit takes two things for granted: that a reading goes up with Jz along a straight line, and that the noise about it is the same Gaussian for each. The chart of one pulse shows both. A strong pulse bends away from the line, since its phase goes round a circle. For coherent light the error over a run stays small while (κT)^{3/2} m³/3 is small against the number of all photons in it, for the largest Jz = m that counts. Light in a Fock or a cat state has no Gaussian noise at all, so more and weaker pulses do not help it."],
    ["How it is worked out", "The light is a wave along the axis that is read, in steps of 0.05 and with no cutoff in photon number. Only the exchange needs number states, and takes enough of them to leave out less than 10⁻⁹. The checks against other programs and proofs are in the guide."],
  ],
});

/** What has been read so far, as a table: every pulse with what was known after it. Another run from the same settings would read something else. */
export function observed(f) {
  const rows = f.mode === "pulses"
    ? [["pulse", "reading", "mean", "spread", "linear fit"], ...f.record.map((r, i) => [i + 1, r.reading, r.mean, r.spread, f.fits?.[i]])]
    : [["t/T", "current", "average", "mean", "mean in the limit", "linear fit", "Kalman", "Kalman spread"],
      ...Array.from({ length: f.k }, (_, i) => [(i + 1) / f.pulses, ...["current", "smooth", "exact", "limit", "fit", "kalman", "kalmanSpread"].map((name) => f.lines[name][i])])];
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
    const { frame: f, params: p } = view.shown;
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

function tell(f, p) {
  const J = `⟨${spinOf(p)}⟩`;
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
        ["Linear fit", k < 0 || !Number.isFinite(f.lines.fit[k]) ? "no signal" : signed(f.lines.fit[k], 2)],
        ["Kalman", k < 0 ? "–" : `${signed(f.lines.kalman[k], 2)} ± ${two(f.lines.kalmanSpread[k])}`],
        ["φ of a pulse", short(f.phase)],
        [turning ? `Phase at ${spinOf(p)} = ${signed(f.edge, 1)}` : `Push at ${spinOf(p)} = ${signed(f.edge, 1)}`, turning ? degrees((bend * 180) / Math.PI) : two(bend)],
        ["Pulse resolves", Number.isFinite(f.resolves) ? `±${f.resolves < 9.95 ? two(f.resolves) : Math.round(f.resolves)}` : "nothing"],
        ["Light read, η", `${Math.round(100 * f.share)}%`],
      ],
    };
  }
  const { last, before, coupled, record } = f;
  return {
    story: said(f, p),
    figure: [last ? signed(last.reading, p.detector === "count" ? 0 : 2) : "–", last ? `reading of pulse ${record.length}` : f.sent ? "on its way" : "no pulse sent yet"],
    rows: [
      [`${J} before`, `${signed(before.mean, 2)} ± ${two(before.spread)}`],
      [nondemolition(p) ? `${J} after` : `${J} entangled`, nondemolition(p) ? (last ? `${signed(last.mean, 2)} ± ${two(last.spread)}` : "–") : `${signed(coupled.mean, 2)} ± ${two(coupled.spread)}`],
      ["Pulse resolves", Number.isFinite(f.resolves) ? `±${f.resolves < 9.95 ? two(f.resolves) : Math.round(f.resolves)}` : p.coupling === "swap" ? "–" : "nothing"],
      ["Linear fit", f.fits?.length ? signed(f.fits.at(-1), 2) : "–"],
      ["Entangled purity", f.purity.toFixed(3)],
      ["Pulses", `${record.length} of ${TRAIN}`],
    ],
  };
}
function said(f, p) {
  const { last, before } = f;
  if (p.coupling === "swap") return last ? "Photons went in and out of the atoms, and each moved one of them between the wells. So the light has changed what it was to read, and the next pulse finds something else." : "Here light and atoms trade: a photon that is taken in moves an atom to the left, and one that is given out moves one to the right. Jz does not survive that.";
  if (p.detector === "count" && p.coupling !== "push") return "A phase shift leaves the photon number alone, so counting photons says nothing about the atoms. It does say by how much the light has turned them.";
  if (!f.line) return p.probe === "fock" ? "A Fock state has no phase, so a shift of its phase cannot be seen. The reading says nothing, and the light only turns the atoms." : "At this angle the mean of the reading does not move with the atoms, so the straight line lies flat. What the reading tells, if anything, is in its shape.";
  const edge = p.phase * (p.count / 2);
  if (!last && before.spread < 0.06) return "The atoms are at one split, a Fock state. The pulse gets one phase for all of them, so it can only confirm where they are.";
  if (!last) return f.purity > 0.98 ? "The pulse hardly notices the atoms: the map of readings is nearly level. Make it stronger, or send many." : "The pulse has met the atoms, and each split of them moved the light by its own amount. With the light left out, the ball has lost what the light could tell apart. Send the pulse to read it.";
  if (p.coupling === "phase" && edge > Math.PI / 2 && before.spread > 1) return "The phase goes so far round that different splits give the same reading. The atoms are left in several places at once.";
  if (last.spread < 0.06) return "The atoms are down to one split, a Fock state, and stay there, whatever further pulses read.";
  if (last.spread < 0.75 * before.spread) return "The reading has picked out the part of the ball that agrees with it. The spin along the axis is sharper than before, and its phase round the equator less so.";
  return "This pulse was weak, so the reading is mostly noise and the state moved only a little. More pulses add up.";
}
function broken(f, p, bend) {
  if (!f.u[0]) return p.probe === "fock" && p.interaction !== "push" ? "A Fock state has no phase to shift, so the current is noise and nothing is learnt." : "The mean of the current does not depend on the atoms here. The limit sees only noise, while the coherences between the splits fade.";
  if (["fock", "cat"].includes(p.probe)) return "The noise of this light is not Gaussian, as the chart of one pulse shows. The limit goes by the mean of the current alone, and misses what the shape of the noise tells. More and weaker pulses do not change that.";
  if (f.like > 0.97) return f.k < 1 ? "Many weak pulses are about to go through. Each alone says next to nothing about the atoms." : "Each pulse is weak, and the two descriptions agree. The state wanders with the current and settles on one split of the atoms.";
  if (bend > 1.2) return "The limit has broken. A pulse this strong turns the light far round its circle, so the reading bends away from the straight line that the limit goes by.";
  if (p.probe === "squeezed" && p.interaction !== "push") return "Squeezed light has photon noise that a quadrature does not show, so part of what happens to the atoms is missing from the limit. A push reads squeezed light without that.";
  return "The two descriptions are drifting apart. The error of each pulse is small, but it is the same each time and adds up. Share the strength out over more pulses, or make them brighter.";
}
