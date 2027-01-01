// Two masses, each in two places at once, and nothing between them but gravity. The four ways that the pair can be turn their phases at four rates, and that
// entangles the masses, if gravity can carry it. The physics is in demos/parts/gravity.js.

import { STORY, choice, define, range } from "./kit/define.js";
import { count, signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { WITNESS, apart, bell, both, casimir, distances, entanglement, entangles, hits, joint, kept, known, mean, pairOf, pull, radius, verdict, witness } from "./parts/gravity.js";
import { MICRO, PICO, draw, hand, micro, seconds, settingsAt, sizeOf, times } from "./parts/gravity-view.js";

export { layoutOf, times } from "./parts/gravity-view.js";
const { PI, abs, cos, max, min, sin, sqrt } = Math;
const CURVE = 240;
/** How far each phase of the map goes either way from 0. */
export const REACH = 3 * PI;
const short = (v) => (v === 0 ? "0" : v < 1e-3 ? times(v, 1) : v < 0.0995 ? v.toFixed(3) : v < 9.95 ? v.toFixed(2) : v < 999.5 ? String(Math.round(v)) : times(v));

export class Pair {
  t = 0;
  end = 1;
  constructor(params, { random = Math.random } = {}) {
    const { gravity, layout, mass, split, gap, held, casimir: near, eps, pressure, temperature, loss, runs, pairs } = params;
    this.held = held;
    this.size = sizeOf(params);
    this.apart = distances({ layout, split: split * MICRO, gap: gap * MICRO });
    const falls = this.apart.map((r) => (gravity === "none" ? 0 : pull(mass * PICO, r)));
    const drawn = this.apart.map((r) => (near === "on" ? casimir(this.size, eps, r) : 0)); // always a quantum force, whatever gravity is
    this.pull = joint(falls);
    this.near = joint(drawn);
    // Only as a quantum link does gravity turn the four ways one by one. A mean pull gives each mass a phase of its own. A link that measures and answers turns them too, and
    // cannot do without noise, of which this is the least there can be (Kafri, Taylor and Milburn 2014).
    this.rates = (gravity === "mean" ? apart(falls) : falls).map((v, k) => v + drawn[k]);
    this.noise = gravity === "measured" ? abs(this.pull) / 2 : 0;
    this.gas = hits({ pressure: 10 ** pressure, temperature, size: this.size }) + loss;
    this.lost = this.gas + this.noise;
    this.rate = joint(this.rates);
    this.curve = Array.from({ length: CURVE + 1 }, (_, i) => known((this.rate * held * i) / CURVE, kept(this.lost, (held * i) / CURVE)));
    this.clean = Array.from({ length: CURVE + 1 }, (_, i) => known((this.pull * held * i) / CURVE, 1));
    // One list of dice for each thing that is measured, thrown once. What they come to is read off anew at every time, so a time always gives the same counts.
    this.runs = Math.round(runs);
    this.dice = WITNESS.map(() => Float64Array.from({ length: this.runs }, random).sort());
    // For the map, each pair has two phases set at random and one throw that says whether both masses leave by their upper exits.
    this.tries = Array.from({ length: Math.round(pairs) }, () => [(2 * random() - 1) * REACH, (2 * random() - 1) * REACH, random()]);
  }
  seek(t) {
    this.t = min(max(t, 0), this.end);
  }
  advance(by) {
    this.seek(this.t + by);
  }
  /** How many of a list of dice fall to each of some chances that add up to 1. */
  #counts(dice, odds) {
    let [sum, before] = [0, 0];
    return odds.map((p, k) => {
      sum += p;
      let [lo, hi] = [0, dice.length];
      while (lo < hi) {
        const mid = (lo + hi) >> 1;
        if (dice[mid] < sum) lo = mid + 1;
        else hi = mid;
      }
      const upTo = k === odds.length - 1 ? dice.length : lo;
      const mine = upTo - before;
      before = upTo;
      return mine;
    });
  }
  frame() {
    const time = this.t * this.held;
    const all = this.rates.map((v) => v * time);
    const keep = kept(this.lost, time);
    const phase = joint(all);
    // Each mass's own phase is taken out, as one does by finding the middle of its fringes, and only what the two share is left.
    const own = apart(all);
    const rho = pairOf(all.map((v, k) => v - own[k]), keep);
    const side = -Math.sign(sin(phase / 2)) || 1; // which of the witness's two signs fits, as one would work out beforehand
    const means = WITNESS.map((name) => mean(rho, name));
    const seen = means.map((m, k) => {
      const [plus] = this.#counts(this.dice[k], [(1 + m) / 2, (1 - m) / 2]);
      return (2 * plus) / this.runs - 1;
    });
    const spread = sqrt(means.reduce((s, m) => s + 1 - m * m, 0));
    const w = witness(means, side);
    return {
      at: this.t, time, held: this.held, phases: all, phase, keep, rho: { re: rho.re, im: rho.im },
      entangled: entanglement(rho), S: bell(rho), contrast: abs(keep * cos(phase / 2)), witness: w, seen: witness(seen, side), error: spread / sqrt(this.runs),
      needs: w < 0 ? (3 * 25 * spread * spread) / (w * w) : Infinity, // runs in all three settings, until it lies five standard errors below 0
      runs: this.runs, landed: this.tries.filter(([a, b, u]) => u < both(phase, keep, a, b)), tried: this.tries.length, curve: this.curve, clean: this.clean, best: max(...this.curve),
      apart: this.apart, rates: this.rates, rate: this.rate, pull: this.pull, near: this.near, lost: this.lost, gas: this.gas, noise: this.noise, size: this.size,
      alive: entangles(phase, this.lost * time),
    };
  }
}

const PLAIN = {
  gravity: "quantum", layout: "line", mass: 40, split: 350, gap: 300, held: 4.9, casimir: "on", pressure: -17, temperature: 4, loss: 0, density: 3.51, eps: 5.7,
};
/** Casimir's share of the entangling phase, against gravity's. */
const share = ({ pull: g, near }) => (g ? abs(near / g) : near ? Infinity : 0);

export default define({
  name: "gravity-entanglement",
  title: "Entangled by gravity",
  tab: "Gravity entanglement",
  line: "Two masses, each in two places, and only gravity between them.",
  shape: "desk",
  modes: "show",
  thumb: { from: 0, to: 1, seconds: 8, width: 640 },
  groups: [["gravity", "Gravity"], ["masses", "Masses"], ["lab", "Vacuum"]],
  params: {
    gravity: choice("Gravity between the masses", [["quantum", "Quantum"], ["measured", "Classical, by measuring"], ["mean", "Classical, by the average"], ["none", "Switched off"]], PLAIN.gravity, { group: "gravity" }),
    show: choice("Large picture", [["map", "Both masses"], ["where", "Where it could work"]], "map", { look: true, group: "gravity" }),
    layout: choice("The places lie", [["line", "In line"], ["beside", "Side by side"]], PLAIN.layout, { group: "masses" }),
    mass: range("Each mass", [0.1, 10000, 0.1], PLAIN.mass, { group: "masses", log: true, text: (v) => `${times(v * PICO)} kg` }),
    split: range("Its two places are apart by", [5, 1000, 1], PLAIN.split, { group: "masses", log: true, text: micro }),
    gap: range("The masses come as near as", [5, 1000, 1], PLAIN.gap, { group: "masses", log: true, text: micro, limits: (p) => [max(5, 2.5e6 * sizeOf(p)), 1000] }),
    held: range("Held for", [0.01, 200, 0.01], PLAIN.held, { group: "gravity", log: true, text: seconds }),
    pressure: range("Gas that is left", [-19, -11, 0.1], PLAIN.pressure, { group: "lab", text: (v) => `${times(10 ** v)} Pa` }),
    casimir: choice("Casimir attraction", [["on", "On, as in nature"], ["off", "Left out"]], PLAIN.casimir, { group: "gravity" }),
    pairs: range("Pairs on the map", [0, 4000, 50], 1500, { group: "gravity", whole: true, text: count }),
    runs: range("Runs for the witness", [50, 20000, 10], 1000, { group: "gravity", log: true, whole: true, text: count }),
    temperature: range("Temperature of the gas", [0.1, 300, 0.1], PLAIN.temperature, { group: "lab", log: true, text: (v) => `${+v.toPrecision(2)} K`, note: "Helium, whose atoms each tell where a mass is when they hit it." }),
    loss: range("Other loss of coherence", [0, 2, 0.005], PLAIN.loss, { group: "lab", text: (v) => `${v.toFixed(3)} a second`, note: "On top of the gas, for each mass: heat radiation, shaking, stray fields, or a collapse of the wave." }),
    density: range("Density of the masses", [1, 22, 0.01], PLAIN.density, { group: "masses", advanced: true, text: (v) => `${v.toFixed(2)} g/cm³`, note: "3.51 is diamond. It sets the size, and with it the gas and the Casimir attraction." }),
    eps: range("Their dielectric constant", [1, 20, 0.1], PLAIN.eps, { group: "masses", advanced: true, text: (v) => v.toFixed(1), note: "5.7 is diamond. For the Casimir attraction." }),
  },
  presets: {
    "There and back": { ...PLAIN },
    "The 2017 proposal": { ...PLAIN, mass: 10, split: 250, gap: 200, held: 2.5, temperature: 0.15, pressure: -15 },
    "2017 in a better vacuum": { ...PLAIN, mass: 10, split: 250, gap: 200, held: 2.5, temperature: 0.15 },
    "Side by side": { ...PLAIN, layout: "beside" },
    "Too close": { ...PLAIN, mass: 10, split: 250, gap: 70, held: 0.6 },
    "Too much gas": { ...PLAIN, pressure: -13.8 },
  },
  clock: { unit: "of the time held", end: 1, rest: 1.4, step: 0.02, pace: () => 0.1, real: { unit: "s", per: (p) => p.held } },
  still: 0.36,
  scrub: { label: "Time", step: 0.002, text: (t, p) => seconds(t * p.held) },
  simulate: (p, { random }) => new Pair(p, { random }),
  readings: (f) => ({ entanglement: f.entangled, phase: f.phase, coherence: f.keep, witness: f.witness, measured: f.seen, error: f.error, S: f.S, contrast: f.contrast, loss: f.lost, casimir: f.near / (f.pull + f.near || 1) }),

  pictures: {
    stage: canvas(draw, {
      label: "A map of how often both masses leave by their upper exits, against the phase set at each, with each mass's own fringes along two edges. Beside it the masses with their four distances, A's state as arrows, and the entanglement against time. A second picture shows for which masses and distances gravity could entangle them. Up and down keys move the masses apart and together, and left and right ones change how far each is split, or in the second picture its mass.",
      hand,
    }),
  },

  words: [
    STORY,
    "Each mass is in two places at once, so the pair can be in four ways, one for each line in the small picture, and gravity is stronger in the ways where the two are closer. Energy turns the phase of a wave, so the four ways turn at four rates. Once they no longer agree, neither mass has a state of its own: the two are entangled, though they never touched.",
    "Nobody has done this. The heaviest grain yet sent along two paths at once, of sodium, had $3 \\times 10^{-22}$ kg, and the smallest whose pull has been measured is a gold ball of 90 mg. The masses here lie in between, a long way from both.",
  ],
  tell: (f, p) => {
    const by = share(f);
    const sigma = f.seen / f.error;
    const start = f.at < 0.02;
    const story = () => {
      if (p.show === "where") {
        return {
          gas: "Too light or too far apart. The gas finds out where a mass is before gravity has entangled the two. Pump harder, under Vacuum, and the dotted corner shrinks.",
          casimir: "Too close. The Casimir attraction adds more than a tenth to what gravity does, so an entangled pair would say little about gravity. Pull the point up.",
          touch: "The two masses would touch. Pull the point up or to the left.",
          null: "Here the entanglement would come from gravity, and faster than the gas can take it. Heavier and closer is quicker, until the Casimir attraction takes over. Pull the point about.",
        }[verdict(settingsAt(p, p.mass, p.gap)).why];
      }
      if (p.gravity === "none") {
        return f.near && f.entangled > 0.005 ? "Gravity is off, and the masses are entangled all the same. The Casimir attraction did that. An experiment has to rule this out, so it keeps the masses far apart."
          : "With gravity off the four phases stay together, and nothing happens. A real experiment would need a run like this one to compare with.";
      }
      if (p.gravity !== "quantum" && f.entangled > 0.005) return "This gravity is classical and entangles nothing. What you see is the Casimir attraction, which is a quantum force at any distance. Move the masses apart and it is gone.";
      if (p.gravity === "mean") return "Each mass feels the pull of the other's average place. That is a phase of A alone and one of B alone, so the grid stays a grid and A's arrows never part. No entanglement, ever.";
      if (p.gravity === "measured") return "Here gravity finds out where each mass is and pushes the other one to fit. A's arrows still part, but finding out costs coherence, so they shrink and the map fades. Even the least it can cost is just enough to keep the pair from getting entangled.";
      if (by > 1 && f.lost < abs(f.rate) / 2) return `The masses come so close that the Casimir attraction entangles them ${by > 20 ? "long before" : "faster than"} gravity does. This would say nothing about gravity.`;
      if (start) return "Both masses have just been split. The bright spots stand in a grid: what A does has nothing to do with B.";
      if (f.entangled === 0) return abs(f.pull) / 2 > f.lost ? "The gas has won. Too many atoms have hit a mass and found out where it was, and what was entangled is now only a mixture." 
        : `The gas is faster than gravity. Atoms that hit a mass find out where it is before there is any entanglement.${f.lost < 1.5 * abs(f.pull) ? " It is a close call, though, and the rate of hits is only good to a factor of a few." : ""}`;
      if (f.entangled > 0.97) return "As entangled as two such masses can be. The map is a checkerboard, yet along its edges there are no fringes left: each mass by itself looks like pure chance, and only the two together have a pattern.";
      const turned = abs(f.phase) % (2 * PI); // where it is on its way there and back
      if (abs(f.phase) > PI && (turned > 1.2 * PI || turned < 0.1 * PI)) return f.contrast > 0.99 ? "The four phases agree again, up to what each mass has by itself, and the entanglement is gone. Hold them longer and it comes back." : "The phases have gone past the point where they differ most, and the checkerboard turns back into a grid.";
      if (f.best < 0.4) return "A little entanglement, and it still counts. One pair does not show it, but many runs do.";
      return "Where B was turns A's state one way or the other. B was in both places, so A by itself is only the middle of the two, and it shrinks. Its fringes fade from the edge of the map while the map itself stays sharp.";
    };
    return {
      story: story(),
      figure: [f.entangled.toFixed(2), `entangled of 1, after ${seconds(f.time)}`],
      bar: { value: f.entangled, mark: f.best > 0.005 ? f.best : null },
      rows: [
        ["Phase Φ", `${abs(f.phase) < 1000 ? signed(abs(f.phase), 2) : times(abs(f.phase))} rad`],
        ["Witness", `${signed(f.seen, 2)} ± ${f.error.toFixed(2)}`],
        ["Below 0 by", sigma < -50 ? "over 50 σ" : sigma < -0.05 ? `${(-sigma).toFixed(1)} σ` : "nothing"],
        ["Runs for 5 σ", Number.isFinite(f.needs) && f.needs < 1e12 ? (f.needs < 30 ? "under 30" : f.needs < 1e6 ? count(Number(f.needs.toPrecision(2))) : times(f.needs)) : "never"],
        ["Best Bell $S$", f.S.toFixed(2)],
        ["Loss", `${short(f.lost)} /s`],
        ["Its limit", `${short(abs(f.rate) / 2)} /s`],
        ["Casimir adds", p.gravity === "none" ? "alone" : by < 0.001 ? "under 0.1%" : by < 1 ? `${(100 * by).toFixed(by < 0.0995 ? 1 : 0)}%` : `${short(by)} times`],
      ],
    };
  },
  notes: [
    ["The proposal", "Bose and others, and Marletto and Vedral, put it forward in 2017 (Physical Review Letters 119, 240401 and 240402), after a thought of Feynman's from 1957. A way in which the masses are $r$ apart turns at $Gm^2/\\hbar r$. What entangles is only the sum $\\Phi = \\varphi(\\mathrm{near}) + \\varphi(\\mathrm{far}) - 2\\varphi(\\mathrm{between})$, because the rest is a phase of one mass alone. With no loss the concurrence is $|\\sin(\\Phi/2)|$."],
    ["The numbers", "“The 2017 proposal” has two diamonds of $10^{-14}$ kg, 250 µm between a mass's places and 200 µm between the masses, for 2.5 s, in helium of $10^{-15}$ Pa and 0.15 K. By gravity alone that gives $\\Phi = 0.31$ and 0.16 of the most entanglement. With the rate of hits worked out here the gas just takes it all, but that rate is only good to a factor of a few, so this says that the vacuum is close to the limit and not that the experiment cannot work. “2017 in a better vacuum” has a hundredth of the gas, and there it shows. “There and back” takes four times that mass a little further apart, so that it all happens within seconds. The masses and dials in the small picture are drawn far too large."],
    ["Losing it", "Every helium atom that hits a mass tells where it is. If each mass keeps a share $e^{-\\gamma t}$ of its coherence, the pair is entangled as long as $|\\sin(\\Phi/2)| > \\sinh(\\gamma t)$, so γ must be below half the rate of Φ. The rate of hits is worked out for a hard ball, good to a factor of a few. By it, the $10^{-15}$ Pa and 0.15 K named in 2017 come out right at that limit, so a real experiment wants better. Heat radiation is not in it."],
    ["Too close", "Any two bits of matter also attract by the Casimir–Polder force, which falls as $1/r^7$ and entangles as well. For diamonds of any size gravity is ten times stronger only from 157 µm on, and weaker below 107 µm. The formula holds for small balls far apart. A metal plate between the masses can block this force and lets them come closer (van de Kamp and others, Physical Review A 102, 062807)."],
    ["The map", "Each mass ends in an interferometer with two exits. The map has the chance that both take the upper one, $\\tfrac14(1 + gc(\\cos \\alpha + \\cos \\beta) + g^2 \\cos \\alpha \\cos \\beta)$, for a phase α set at A and β at B, up to one and a half turns either way. Here $c = \\cos(\\Phi/2)$, and $g = e^{-\\gamma t}$ is the coherence that is left. Each dot is a pair whose two phases were set at random and that did take both. Colour is the phase of the amplitude, and it fades with the coherence. One could also think of two screens on which the masses land, but for grains this heavy the fringes there would be some $10^{-17}$ m apart after a second."],
    ["The arrows", "A's state is a point on a ball, and all that happens here is on its equator, drawn from above, with the phase running anticlockwise. The two thin arrows are A's state if B was found left or right, and the thick one is A with nothing known about B, which is halfway between their tips. Its length is the contrast of A's fringes."],
    ["How it is seen", "Each mass's spin remembers its place. The two spins are measured in three pairs of directions, and 1 − XX − YZ − ZY adds up to less than 0 only for an entangled pair (Chevalier, Paige and Kim, Physical Review A 102, 022428). The map shows XX, and the arrows YZ. Neither proves anything by itself, since the measuring gravity has some of both. It takes them together. The signs are for the masses in line at first. They turn for side by side, and each time the entanglement comes back."],
    ["Where it could work", "The second picture keeps your vacuum, your split and your way of placing the masses, and asks for each mass and distance whether a quantum gravity could be seen: entanglement has to come faster than the gas takes it, and the Casimir attraction must add less than a tenth. Dotted lines give the lossless time, in which gravity alone would entangle them fully if nothing were lost, and the words at the point say how far they get with what is lost. The open ring is where the 2017 proposal has its masses, with a split of its own."],
    ["What it would show", "The claim: two systems that only touch something classical between them cannot become entangled, so if gravity is what passes between the masses, gravity is not classical. That would rule out both classical gravities offered here. It would not catch a graviton, and all of it is worked out with Newton's $1/r$."],
    ["What is disputed", "The argument takes for granted that gravity is a separate go-between, with states of its own, that meets one mass at a time. Hall and Reginatto (2018) have a classical model that breaks the rule. Fragkos, Kopp and Pikovski (2022) say that relativity does not force a go-between on us, and Di Biagio (2025) that quantum field theory itself does not have one in that sense. Trillo and Navascués (2025) find entanglement in the model of Diósi and Penrose, whose gravity is classical. Aziz and Howl (Nature 646, 813, 2025) find some with any classical gravity, once matter is a quantum field. Diósi, and Marletto, Oppenheim, Vedral and Wilson, answered that it is not there or that gravity did not carry it. Even so, Fragkos and colleagues say, it would be the first test of the gravity of something in two places at once."],
    ["The two classical gravities", "“The average pull” is Newton's law with the mean place of the other mass, the simplest form of what is called semiclassical gravity. “It measures and answers” is the model of Kafri, Taylor and Milburn (New Journal of Physics 16, 065020, 2014) with the least noise that it can have. They are two examples and do not stand for every classical theory."],
    ["What is left out", "The masses are balls that stand still in their places, held there from one moment to the next. Splitting them, bringing them together and their fall take no time here. Clocks run alike everywhere, so nothing here is about how gravity acts on time."],
  ],
});
