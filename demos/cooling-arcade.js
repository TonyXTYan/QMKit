// The cooling arcade: a magneto-optical trap to play in. Atoms fly in, six beams of light slow them, and a field makes a middle for them to gather in. The player has the laser's
// frequency, its power and the field. The physics is in parts/mot.js, the rounds are in parts/mot-rounds.js and the pictures in parts/mot-view.js.

import { STORY, choice, define, range } from "./kit/define.js";
import { inTurn } from "./kit/effects.js";
import { gentle } from "./kit/gentle.js";
import { canvas } from "./kit/pictures.js";
import { ATOMS, balance } from "./parts/mot.js";
import { ROUNDS, Rounds } from "./parts/mot-rounds.js";
import { FADERS, PULL, chart, draw, shareOf, under, valueAt, warm } from "./parts/mot-view.js";

const { min, round } = Math;
const free = ({ game }) => game === "free";
const fixed = (v, digits) => v.toFixed(digits).replace("-", "−");
const size = (v) => (v < 1 ? v.toFixed(2) : v.toFixed(1));

// --- hands -------------------------------------------------------------------------------------------------------------------------------------
const pull = (p, state, view) => {
  const { held } = state.keep;
  if (held.bar) view.set({ [held.bar.name]: Number(valueAt(held.bar.name, 1 - (p.y - held.bar.y) / held.bar.h).toPrecision(3)) });
  else if (held.speeds) view.set({ detuning: Number((held.detuning + ((p.y - held.y0) / (held.speeds.h / 2)) * PULL).toFixed(2)) });
  else view.act("look", -0.008 * (p.x - held.x), 0.008 * (p.y - held.y));
  Object.assign(held, { x: p.x, y: p.y });
};
const start = ({ frame }, view) => {
  if (frame.game === "free" || (!frame.show && frame.phase !== "over")) return false;
  if (!frame.show && frame.since < frame.ended + 0.55) return true; // the photograph is only just taken
  view.act("begin");
  view.play();
  return true;
};
/** Whether a slider or the picture of the speeds is under a finger. Elsewhere a stroke sideways turns the trap. */
const holds = (p, state) => {
  const at = under(p, state);
  return Boolean(at?.bar || at?.speeds);
};
const hand = gentle({
  down(p, state, view) {
    const at = under(p, state);
    if (!at) return start(state, view);
    if (state.frame.phase === "over") return start(state, view);
    const began = start(state, view);
    state.keep.held = { ...at, x: p.x, y: p.y, y0: p.y, detuning: view.params.detuning };
    if (at.bar) pull(p, state, view);
    return began || true;
  },
  move(p, state, view) {
    if (state.keep.held) pull(p, state, view);
    return true;
  },
  up(p, { keep }) {
    keep.held = null;
    return true;
  },
  cancel(p, { keep }) {
    keep.held = null;
    return true;
  },
  keys: { " ": "Start a round", w: "More power", s: "Less power" },
  /** Up and down arrows tune the laser, left and right the field, W and S the power, and Enter starts. */
  key(key, state, view) {
    const { params } = view;
    if (key === "Enter" || key === " ") return start(state, view);
    const by = { ArrowUp: ["detuning", -0.2], ArrowDown: ["detuning", 0.2], ArrowRight: ["gradient", 0.03], ArrowLeft: ["gradient", -0.03], w: ["power", 0.04], s: ["power", -0.04] }[key.length === 1 ? key.toLowerCase() : key]; // with Caps Lock too
    if (!by) return false;
    const [name, step] = by;
    view.set({ [name]: name === "detuning" ? Number((params.detuning + step).toFixed(2)) : Number(valueAt(name, shareOf(name, params[name]) + step).toPrecision(3)) });
    return true;
  },
}, { takes: (p, state) => state.frame.phase === "over" || (state.frame.show && state.frame.game !== "free") || !holds(p, state) });

/** On the site, under the settings: the most points of each round, kept in this browser. */
function keeper(view, parent) {
  const slot = "qmkit-cooling-arcade";
  let kept = {};
  try {
    for (const [id, v] of Object.entries(JSON.parse(localStorage.getItem(slot)) ?? {})) if (ROUNDS[id]?.stars && Number.isInteger(v) && v > 0) kept[id] = v;
  } catch { /* nothing can be kept here, so a record lasts as long as the page */ }
  const words = Object.assign(document.createElement("p"), { className: "key" });
  parent.append(words);
  let told = "";
  view.on("frame", () => {
    const { frame } = view.shown;
    const { game, show, result } = frame;
    if (result && !show && result.points > (kept[game] ?? 0)) {
      kept = { ...kept, [game]: result.points };
      try {
        localStorage.setItem(slot, JSON.stringify(kept));
      } catch { /* as above */ }
    }
    const now = kept[game] ? `Your record in this round, on this device: ${kept[game]} points.` : "";
    if (now !== told) words.textContent = told = now;
  });
}

const more = (words, limits, value, rest = {}) => range(words, limits, value, { when: free, ...rest });
export default define({
  name: "cooling-arcade",
  title: "Cooling arcade",
  shape: "full",
  compact: true,
  kind: "games",
  line: "Tune three knobs to catch flying atoms with light, then chill them.",
  thumb: { from: 8, to: 27.9, seconds: 9, width: 520 },
  modes: "game",
  params: {
    game: choice("Round", Object.entries(ROUNDS).map(([id, { words }]) => [id, words]), "first"),
    detuning: range("Laser frequency, from the atoms' line", [-14, 2, 0.05], -2, { text: (v) => `${fixed(v, 1)} linewidths` }),
    power: range("Power of each beam", [FADERS.power.least, FADERS.power.most, 0.01], 1, { log: true, text: (v) => `${size(v)} × saturation` }),
    gradient: range("Field of the coils", [FADERS.gradient.least, FADERS.gradient.most, 0.5], 12, { log: true, text: (v) => `${v.toFixed(0)} G/cm` }),
    atom: choice("Atom", Object.entries(ATOMS).map(([id, { words }]) => [id, words]), "rubidium", { when: free }),
    stream: more("Atoms coming in", [0, 40, 1], 14, { advanced: true, text: (v) => `${v} a second of film` }),
    speed: more("Their speed", [5, 150, 1], 32, { advanced: true, text: (v) => `${v} m/s` }),
    spread: more("Spread of the speeds", [0, 0.6, 0.05], 0.3, { advanced: true, text: (v) => `±${round(100 * v)}%`, note: "Of the mean speed, one standard deviation." }),
    waist: range("Radius of the beams", [4, 16, 0.5], 10, { advanced: true, text: (v) => `${v.toFixed(1)} mm`, note: "Where a beam has $1/e^2$ of its brightness in the middle. Wider beams have longer to stop an atom that comes in off the axis." }),
    wander: more("The laser drifts by", [0, 3, 0.1], 0, { advanced: true, text: (v) => `±${v.toFixed(1)} linewidths`, note: "About as far as this either way, slowly and never twice the same." }),
    lifetime: more("An atom stays before the warm gas hits it", [2, 2000, 1], 2000, { advanced: true, log: true, text: (v) => `${v.toFixed(0)} ms`, note: "On average. In a real chamber with a good vacuum it is seconds, which is hours of this film." }),
    weight: more("Atoms that a dot stands for", [1, 1e7, 1], 1e4, { advanced: true, log: true, text: (v) => (v < 1e3 ? v.toFixed(0) : `${(v / 1e3).toFixed(v < 1e4 ? 1 : 0)} thousand`), note: "Counts for the density, and for helium for how often two atoms destroy each other." }),
    slow: range("Speed of the film", [0.25, 2, 0.05], 1, { advanced: true, text: (v) => `${v.toFixed(2)}×`, note: "At 1× a second of film is a millisecond or less of the trap, more for heavy atoms than for light ones." }),
  },
  presets: {
    "A trap that fills": { game: "free", atom: "rubidium", detuning: -2, power: 1, gradient: 12, speed: 32, stream: 14 },
    "Far below the line, for fast atoms": { game: "free", atom: "rubidium", detuning: -7, power: 6, gradient: 20, speed: 45, stream: 14 },
    "Faint light, close to the line": { game: "free", atom: "rubidium", detuning: -0.6, power: 0.05, gradient: 12, speed: 6, stream: 6 },
    "Above the line": { game: "free", atom: "rubidium", detuning: 0.6, power: 1, gradient: 12, speed: 15, stream: 14 },
    "Hardly any field": { game: "free", atom: "sodium", detuning: -1.5, power: 1, gradient: 2, speed: 35, stream: 14 },
    "Helium that destroys itself": { game: "free", atom: "helium", detuning: -3, power: 3, gradient: 40, speed: 35, stream: 25, weight: 1e5 },
  },
  clock: { unit: "s", step: 0.25, most: 0.1, pace: () => 1 },
  still: 17,
  heavy: true,
  backends: ["js"],
  simulate: (params, { random }) => new Rounds(params, { random }),
  readings: ({ read, set, caught, lost, points, reach, line, flux, weight }) => ({
    held: read.many, caught, lost: lost.away + lost.pairs + lost.gas, points, temperature: read.kelvin, limit: line.coldest,
    density: read.dense, width: read.size ? read.size[0] : null, excited: read.excited, fastest: reach, detuning: set.detuning, loading: flux * weight,
  }),
  again: { label: "Start again", act: "anew" },
  buttons: [
    { label: "Hold: light off", hold: ["drop", true], release: ["drop", false], when: free },
  ],
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: "Drag the upper band to tune the laser.",
      label: "Six beams of light cross between two coils, and atoms fly in from the left. Below, every atom's speed against its place, with the two bands in which the light pushes. Drag the upper band to tune the laser, and the two sliders for the power and the field. With the keyboard, up and down arrows tune the laser, left and right change the field, W and S the power, and Enter starts a round.",
    }),
    chart: canvas(chart, { label: "How many atoms are held, over the round" }),
  },
  sound: {
    says: "A short high note for each atom that is caught, higher as the cloud grows, and a low knock where atoms are lost: thrown out, or destroyed by each other. Rising notes for each star at the end.",
    hear: ({ frame, t }, { frame: was, t: before }) => {
      const notes = [];
      if (frame.caught < was.caught || frame.since < was.since) return notes;
      const n = min(frame.caught - was.caught, 6);
      for (let i = 0; i < n; i++) notes.push({ body: "tick", pitch: 520 + 3 * min(frame.caught - n + i, 300), seconds: 0.07, loud: 0.16, t: before + ((i + 1) / n) * (t - before), after: 0.02 * i });
      const gone = frame.lost.away + frame.lost.pairs + frame.lost.gas - was.lost.away - was.lost.pairs - was.lost.gas;
      if (gone > 0) notes.push({ body: "knock", pitch: 150, seconds: 0.16, loud: 0.1 + 0.03 * min(gone, 6), t });
      if (frame.phase === "over" && was.phase !== "over") notes.push(...inTurn([523, 659, 784, 1047].slice(0, 1 + frame.result.stars), { loud: 0.2, seconds: 0.5 }));
      return notes;
    },
  },
  tools: keeper,
  words: [
    "The light is tuned a little below the atoms' own frequency. An atom that flies towards a beam sees that beam shifted up onto its line, takes photon after photon from it, and slows down.",
    STORY,
    "In the lower picture every dot is an atom, its speed against its place. The bright band is where the light pushes back. Pull it to where the atoms are, and bring it down as they slow. Below zero frequency difference the same light drives them out.",
  ],
  tell: (frame, params) => {
    const { read, line, set, phase, show, result, points, reach, lost, dark, flux, weight, pace } = frame;
    const ratio = read.kelvin ? read.kelvin / line.coldest : null;
    const calm = balance(line, set);
    const helium = frame.game === "metastable" || (free(params) && params.atom === "helium");
    let story;
    if (dark) story = "The light and the field are off. The cloud falls and spreads by the speeds that it had, which is how its temperature is measured in a laboratory.";
    else if (phase === "over") story = result.points ? `${result.many} atoms at ${warm(result.kelvin)}: ${result.points} points. ${result.stars === 3 ? "Three stars, hardly to be beaten." : frame.game === "metastable" ? "Many helium atoms destroy each other where the cloud is dense and bright. Try less field at the end." : "Closer to half a linewidth and with less power they get colder."}` : "Hardly an atom was left. Stay below the atoms' frequency, and give the cloud time to settle.";
    else if (show) story = "This is a show round. Press on the picture, or take hold of a knob, to play.";
    else if (set.detuning >= 0) story = "The laser is above the atoms' frequency. Now they take more light from the beam that they fly away from, and speed up.";
    else if (phase === "cool") story = "No more atoms come. Bring the laser closer to the line and turn its power down: each photon that an atom takes and gives back is a kick, and fewer of them leave it colder.";
    else if (frame.game === "chase") story = "These come in bunches, too fast for any light that stays where it is. Meet them with the band, and lead them down with it as they slow.";
    else if (helium) story = "Two helium atoms in this state carry enough energy to destroy each other when they meet, and light makes it far more likely. Keep the laser well below the line, and the cloud wide.";
    else if (frame.game === "drift") story = "This laser does not stay where you put it. Follow it, and never let it cross to the atoms' frequency.";
    else story = "Far below the line, with strong light, the trap reaches out for fast atoms. How fast one can be and still be stopped is marked beside the band.";
    return {
      story,
      figure: [String(read.many), read.many === 1 ? "atom held" : "atoms held"],
      bar: { value: ratio ? min(1 / ratio, 1) : 0, mark: null },
      key: "Line: the atoms held, over the round. Bar: how close to the lowest temperature that this cooling can reach.",
      rows: [
        ["Points", free(params) ? null : String(points)],
        ["Temperature", ratio ? `${warm(read.kelvin)}, ${ratio.toFixed(ratio < 10 ? 1 : 0)} × the limit` : "–"],
        ["Where kicks and friction balance", calm ? warm(calm) : "nowhere"],
        ["Lowest possible", `${warm(line.coldest)}, at $-\\tfrac12$ linewidth`],
        ["Fastest atom that is stopped", reach ? `${reach.toFixed(0)} m/s` : "none"],
        ["Radius of the cloud", read.size ? `${read.size[0].toFixed(2)} mm` : "–"],
        ["Density in the middle", read.dense ? `${read.dense.toExponential(1).replace("e+", " × 10^").replace(/\^(\d+)/, (_, d) => d.replace(/\d/g, (v) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[v]))} per cm³` : "–"],
        ["Share of the time an atom is excited", `${(100 * read.excited).toFixed(1)}%`],
        ["Loading, in atoms a second", free(params) ? (flux * weight * 1e3).toExponential(1).replace("e+", " × 10^").replace(/\^(\d+)/, (_, d) => d.replace(/\d/g, (v) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[v])) : null],
        ["Lost: thrown out, by collisions", `${lost.away}, ${lost.pairs + lost.gas}`],
        ["A second of film is", `${pace < 0.1 ? pace.toFixed(2) : pace.toFixed(1)} ms`],
      ],
    };
  },
  notes: [
    ["What is computed", "Every dot is an atom with a place and a speed. In each step it takes a random number of photons from the six beams, with chances that follow from its speed, its place and the field there, and gives each of them back in a random direction. Every photon taken and given is a kick of $\\hbar k$, 6 mm/s for rubidium. The atom also falls. The dots are points and not waves, and nothing about friction, a spring or a temperature is put in: they come out."],
    ["Why it slows", "Light a little below the atom's frequency is shifted up onto it for an atom that flies towards the light. So that beam pushes more than the one from behind, and the atom slows down, whichever way it goes. Above the line it is the other way round, and the same light speeds atoms up."],
    ["Why it gathers", "The two coils make a field that is zero in the middle and grows from there. It shifts the atom's three lines apart, and light that turns the right way finds the line that brings the atom back closest. That is what makes this a trap, and it is why the band in the lower picture leans."],
    ["How cold", "The kicks never stop, so the atoms never rest. Friction and kicks balance at $kT = \\hbar\\Gamma(1 + 6s + 4\\delta^2)/8|\\delta|$, with $s$ the power of each beam against saturation and δ the frequency in linewidths from the line. The lowest is $\\hbar\\Gamma/2$, for faint light half a linewidth below the line: 146 µK for rubidium. That is the Doppler limit, and more points are given the closer a cloud comes to it."],
    ["Helium", "Metastable helium carries 20 eV inside. When two such atoms meet they may both be lost, and far more often while light excites them. The rates are measured ones, by Tol and others and Stas and others. A small, bright cloud destroys itself. So hold it wide with the light far from the line, as laboratories do, and turn the field down when you cool it at the end. The light of helium is infrared, so it is drawn here in the colour of the lines."],
    ["The lower picture", "Every atom's speed towards the right against its place. In the two bands an atom's speed brings the light onto its line, and it is pushed back hard: down in the upper band and up in the lower one, as the small arrows say. The triangle at the left edge marks the fastest atom that would be stopped by the light as it is now, on its way through the middle of the beams."],
    ["What is left out", "Real rubidium and sodium get colder than this, because their ground state has several sublevels that patterns of polarisation can use. That was a surprise when it was found in 1988. They also have a second ground state, from which a second laser has to bring them back. Atoms in a large cloud push each other apart with the light that they scatter. None of the three is here. The atoms have one ground state, and one dot does not feel the next, except for helium's losses."],
    ["How good the push is", "For an atom at rest it is exact. For moving ones the rule for which beams saturate the atom together goes between two limits that are right. Held against the optical Bloch equations for a line of atoms in two beams, the push is off by 1% to 10% of the strongest one, more for more power. Clouds of 300 dots have the temperatures that the theory gives, within 3% for rubidium. Sodium and strontium do as well."],
    ["Time and size", "The film is slowed down 600 times or more, and 14,000 times in the round with strontium. The picture is 48 mm wide, and the beams are cut off nowhere: they fade as a Gaussian does. Dots are drawn far larger than atoms. In a real trap there would be a thousand to ten million for each."],
    ["Where to read more", "T. W. Hänsch and A. L. Schawlow, Optics Communications 13, 68 (1975), had the idea. E. L. Raab, M. Prentiss, A. Cable, S. Chu and D. E. Pritchard, Physical Review Letters 59, 2631 (1987), built the first trap of this kind, for sodium. P. D. Lett and others, Journal of the Optical Society of America B 6, 2084 (1989), have the theory used here. P. J. J. Tol and others, Physical Review A 60, R761 (1999), and R. J. W. Stas and others, Physical Review A 73, 032713 (2006), measured what helium atoms do to each other. The lines of the atoms are from D. A. Steck's data for rubidium and sodium, M. Yasuda and others (2006) for strontium, and E. Courtade and others (2002) for helium."],
  ],
});
