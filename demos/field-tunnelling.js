// PARKED: we don't understand this lab yet, and it is not merged into main until we do. docs/field-tunnelling.md lists what is open.
//
// Tunnelling as quantum field theory has it: a particle meets the wall any number of times, each number is a Feynman diagram, and the diagrams add up to the wave that
// tunnels. Then one loop: the particle gives off a second particle and takes it back. The physics is in demos/parts/wall-sums.js and demos/parts/wall-loop.js.

import { STORY, choice, define, range } from "./kit/define.js";
import { percent } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { change, chart, draw, short } from "./parts/wall-view.js";
import { amplitudes, forms, halo, momentumAt, phases, steps, table, threshold, turns } from "./parts/wall-loop.js";
import { continued, density, exact, growth, over, reader, series, size2, slices, sums } from "./parts/wall-sums.js";

const { PI, abs, floor, hypot, max, min } = Math;
export const MOST = 24; // meetings in a run
const AXIS = 96; // momenta along the chart
const THIN = new Set(["thin", "two"]);

/** Remembers the last few answers, for what takes longer than a frame. */
const kept = (work, most = 6) => {
  const known = new Map();
  return (...given) => {
    const key = JSON.stringify(given);
    if (!known.has(key)) {
      if (known.size >= most) known.delete(known.keys().next().value);
      known.set(key, work(...given));
    }
    return known.get(key);
  };
};
/** What the settings come to: which wall there is, and a spin and a momentum that go with it. */
export function meant(p) {
  const loop = p.show === "loop";
  const wall = loop ? p.walls : p.wall;
  return {
    loop, wall, spin: THIN.has(wall) ? "zero" : p.spin, p: loop ? min(p.p, 0.97 * threshold(p.other)) : p.p,
    strength: p.strength, height: p.height, width: p.width, gap: p.gap,
  };
}
const endOf = (wall) => 2.5 * max(1, wall / 3); // of the chart, in mc

/** The chance to get through against the momentum: exact, and for each number of diagrams. */
const against = kept((it) => {
  const wall = slices(it, 80);
  const top = THIN.has(it.wall) ? endOf(it.strength) : max(2.5, 1.3 * over(it.height));
  const p = Array.from({ length: AXIS }, (_, i) => (top * (i + 0.5)) / AXIS);
  const all = p.map((q) => sums(series(wall, q, { spin: it.spin, most: MOST }).T).map(size2));
  const grows = p.map((q) => growth(wall, q, { spin: it.spin }));
  const last = grows.findLastIndex((g) => g > 1);
  const fails = last < 0 ? 0 : last === AXIS - 1 ? top : p[last] + ((p[last + 1] - p[last]) * (grows[last] - 1)) / (grows[last] - grows[last + 1]);
  return {
    p, top, grows, fails, exact: p.map((q) => size2(exact(wall, q, { spin: it.spin }).T)), series: Array.from({ length: MOST + 1 }, (_, n) => all.map((s) => s[n])),
    climb: THIN.has(it.wall) ? null : over(it.height),
  };
});

const known = kept((setting, which) => table({ ...setting, top: 0.97 * threshold(setting.M) }, which));

/** What the loops change at one momentum: each as a share of the chance to get through, to first order in µ², and the chance with all of them. */
export function corrected({ p, g, a, M, mu }, form, which) {
  const each = turns({ p, g, a, M }, form, which);
  const bare = phases(p, g, a).map(({ delta }) => delta);
  const { T } = amplitudes(bare);
  const [even, odd] = bare;
  // T = (e^{2iδ₁} + e^{2iδ₂})/2, so a turn of the phases by x and y changes |T|² by 2 Re(T̄ i(x e^{2iδ₁} + y e^{2iδ₂})), which is sin(2δ₁ − 2δ₂)(y − x).
  const share = ([x, y]) => (mu * mu * Math.sin(2 * (even - odd)) * (y - x)) / size2(T);
  const parts = Object.fromEntries(Object.entries(each).map(([name, v]) => [name, share(v)]));
  parts.wall = parts.stronger + parts.spread;
  parts.rest = parts.spread + parts.lines + parts.cloud;
  parts.all = parts.stronger + parts.rest;
  const turned = bare.map((d, i) => d + mu * mu * Object.values(each).reduce((s, v) => s + v[i], 0));
  const next = amplitudes(turned);
  return { parts, T: next.T, R: next.R, T2: size2(next.T), bare: size2(T) };
}

/** A sum of diagrams with n meetings, or the loops with momenta up to a limit. */
export class Meetings {
  t = 0;
  end = MOST;
  constructor(params) {
    this.set(params);
  }
  set(params) {
    this.params = params;
    const it = (this.it = meant(params));
    const { p, spin } = it;
    const wall = slices(it);
    this.wall = wall;
    const made = series(wall, p, { spin, most: MOST, waves: true });
    this.terms = made.T;
    this.sums = sums(made.T);
    this.back = sums(made.R);
    this.made = made;
    this.exact = exact(wall, p, { spin, waves: true });
    this.grows = growth(wall, p, { spin, rounds: 200 });
    this.guesses = this.sums.map((_, n) => (n < 2 ? null : continued(this.sums.slice(0, n + 1))));
    const asks = THIN.has(it.wall)
      ? { wall: it.wall, spin, strength: it.strength, gap: it.wall === "two" ? it.gap : 0 }
      : { wall: it.wall, spin, height: it.height, width: it.width };
    this.map = against(asks);
    // The wave, a few of its lengths to each side of the wall
    const half = min(max(wall.ends[1] + (1.5 * PI) / p, 3), 16);
    const n = 240;
    this.z = Array.from({ length: n + 1 }, (_, i) => half * ((2 * i) / n - 1));
    this.read = reader(wall);
    this.all = this.#wave(this.exact.a, this.exact.b, this.exact.T, this.exact.R);
    const highest = max(...wall.g);
    this.shape = THIN.has(it.wall) ? null
      : it.wall === "block" ? [[wall.ends[0], 1], [wall.ends[1], 1]].map(([z, v]) => [z, (v * it.height) / 2])
        : wall.z.map((z, i) => [z, ((wall.g[i] / highest) * it.height) / 2]);
    this.loop = it.loop ? this.#loops() : null;
  }
  #wave(a, b, T, R) {
    const at = this.read(a, b, T, R);
    const { p, spin } = this.it;
    return this.z.map((z) => {
      const [u, v] = at(z);
      return density(u, v, p, z, spin);
    });
  }
  #loops() {
    const { it, params } = this;
    const setting = { g: it.strength / 2, a: it.wall === "two" ? it.gap / 2 : 0, M: params.other };
    const mu = params.coupling;
    const which = params.loops;
    const here = corrected({ ...setting, p: it.p, mu }, forms({ ...setting, p: it.p }, which), which);
    const form = known(setting, which);
    const top = 0.97 * threshold(setting.M);
    const curve = Array.from({ length: 140 }, (_, i) => 0.02 + ((top - 0.02) * i) / 139).map((p) => {
      const { parts, T2, bare } = corrected({ ...setting, p, mu }, form(p), which);
      return { p, T2, bare, stronger: parts.stronger, all: parts.all };
    });
    const far = setting.a + 2.6 / (1 + setting.M);
    const z = Array.from({ length: 90 }, (_, i) => (far * (i + 0.5)) / 90);
    const shells = halo({ ...setting, p: it.p }, z).map((v) => v.map((x) => mu * mu * x)).reverse(); // from slow to fast
    if (shells.length !== steps.length) throw new Error("a shell for each step");
    const pushes = [new Float64Array(z.length)];
    for (const shell of shells) pushes.push(pushes.at(-1).map((v, i) => v + shell[i]));
    return { ...here, ...setting, mu, curve, z, pushes, top };
  }
  seek(t) {
    this.t = min(max(t, 0), this.end);
  }
  advance(by) {
    this.seek(this.t + by);
  }
  frame() {
    const { t, it, made, sums: S, back } = this;
    const n = min(floor(t + 1e-9), MOST);
    const share = n === MOST ? 0 : t - n;
    const now = this.#wave(made.a[n], made.b[n], S[n], back[n]);
    const frame = {
      t, n, share, p: it.p, terms: this.terms, sums: S, exact: { T: this.exact.T, R: this.exact.R }, T2: size2(this.exact.T), sum: S[n], guess: this.guesses[n], grows: this.grows,
      map: this.map, profile: { z: this.z, now, all: this.all, ends: this.wall.ends, shape: this.shape }, loop: null,
    };
    if (this.loop) {
      const { pushes, z, ...rest } = this.loop;
      const x = t / MOST; // how far out the loop's momentum has got
      const upto = steps.filter((s) => s <= x).length;
      const [low, high] = [upto ? steps[upto - 1] : 0, steps[upto] ?? 1];
      const part = min(max((x - low) / (high - low), 0), 1);
      frame.loop = { ...rest, limit: x >= 1 ? Infinity : momentumAt(x), halo: { z, all: pushes.at(-1), now: pushes[upto].map((v, i) => v + ((pushes[upto + 1] ?? pushes[upto])[i] - v) * part) } };
    }
    return frame;
  }
}

const START = { show: "sum", wall: "thin", spin: "zero", p: 1, strength: 1.6, height: 1, width: 1, gap: 3, walls: "thin", coupling: 3, other: 1, loops: "wall" };
const thinNow = (p) => THIN.has(p.show === "loop" ? p.walls : p.wall);
const twoNow = (p) => (p.show === "loop" ? p.walls : p.wall) === "two";
const summing = (p) => p.show === "sum";
const looping = (p) => p.show === "loop";
const reach = (f) => (f.loop.limit === Infinity ? "any" : `${short(f.loop.limit)} mc`);

export default define({
  name: "field-tunnelling",
  title: "Tunnelling, diagram by diagram",
  tab: "Tunnelling by diagrams",
  line: "Feynman diagrams add up to a particle that tunnels, even where their sum fails.",
  shape: "tall",
  heavy: true, // two walls far apart with a loop take most of a second
  modes: "show",
  backends: ["js"], // its sums are not the library's
  thumb: { from: 0, to: MOST, seconds: 8, width: 640 },
  params: {
    show: choice("Picture", [["sum", "Diagram by diagram"], ["loop", "One loop"]], START.show),
    wall: choice("Wall", [["thin", "Thin"], ["two", "Two thin"], ["block", "Block"], ["bump", "Smooth"]], START.wall, { when: summing }),
    walls: choice("Walls", [["thin", "One thin"], ["two", "Two thin"]], START.walls, { when: looping }),
    spin: choice("Particle", [["zero", "Spin 0"], ["half", "Spin ½"]], START.spin, { when: (p) => summing(p) && !thinNow(p) }),
    p: range("Momentum", [0.05, 4, 0.01], START.p, { text: (v) => `${v.toFixed(2)} mc`, limits: (p) => [0.05, p.show === "loop" ? min(4, floor(97 * threshold(p.other)) / 100) : 4] }),
    strength: range((p) => (twoNow(p) ? "Strength of both walls" : "Strength of the wall"), [0.1, 12, 0.1], START.strength, { when: thinNow, text: (v) => `${v.toFixed(1)} mc/ħ` }),
    gap: range("Gap between them", [0.2, 8, 0.1], START.gap, { when: twoNow, text: (v) => `${v.toFixed(1)} ħ/mc` }),
    height: range("Height of the wall", [0.05, 1.9, 0.05], START.height, { when: (p) => !thinNow(p), text: (v) => `${v.toFixed(2)} mc²` }),
    width: range("Width of the wall", [0.2, 3, 0.1], START.width, { when: (p) => !thinNow(p), text: (v) => `${v.toFixed(1)} ħ/mc` }),
    coupling: range("Coupling µ to the second particle", [0, 4, 0.1], START.coupling, { when: looping, text: (v) => `${v.toFixed(1)} mc/ħ` }),
    other: range("Mass of the second particle", [0.2, 3, 0.1], START.other, { when: looping, text: (v) => `${v.toFixed(1)} m` }),
    loops: choice("Loops", [["wall", "Round the wall"], ["lines", "And φ's own cloud"], ["all", "And the wall's cloud"]], START.loops, {
      when: looping, advanced: true, note: "The first kind is the one in the paper's formula. The second acts between two meetings with the wall. The third depends on how much Φ the wall carries by itself, taken here as none for a weak wall.",
    }),
    zoom: choice("The arrows' picture", [["follow", "Fits the arrows"], ["still", "Stays the same size"]], "follow", { when: summing, look: true, advanced: true, note: "Where the series fails the arrows soon leave a picture that stays." }),
  },
  presets: {
    "It adds up": { ...START },
    "The sum fails": { ...START, p: 0.6 },
    "Two walls, on resonance": { ...START, wall: "two", strength: 4, gap: 3, p: 0.82 },
    "Through a block": { ...START, wall: "block", p: 0.9 },
    "With spin ½": { ...START, wall: "block", spin: "half", p: 1.3 },
    "One loop": { ...START, show: "loop", strength: 3, p: 0.5 },
    "A loop on a resonance": { ...START, show: "loop", walls: "two", strength: 6, gap: 3, p: 0.84, loops: "lines" },
  },
  clock: { unit: "meetings", end: MOST, rest: 2.5, step: 1, pace: (p) => (p.show === "loop" ? 6 : 1.5) },
  still: 7,
  scrub: { label: "So far", step: 0.05, text: (t, p) => (p.show === "loop" ? (t >= MOST ? "all momenta in the loop" : `momenta up to ${short(momentumAt(t / MOST))} mc`) : `${floor(t + 1e-9)} meeting${floor(t + 1e-9) === 1 ? "" : "s"}`) },
  simulate: (p) => new Meetings(p),
  readings: (f) => ({
    through: f.T2, amplitude: f.exact.T, sum: f.sum, continued: f.guess, growth: f.grows, fails: f.map.fails,
    ...(f.loop ? { withLoops: f.loop.T2, change: f.loop.parts.all, stronger: f.loop.parts.stronger, spread: f.loop.parts.spread, lines: f.loop.parts.lines, cloud: f.loop.parts.cloud } : {}),
  }),
  pictures: {
    stage: canvas(draw, {
      label: "On top the Feynman diagrams so far, with none, one, two and more meetings with the wall. Under them their amplitudes as arrows laid head to tail, with a ring where all of them together lead, and the size of the wave on both sides of the wall. For one loop: the diagrams with a loop, where the loops push on the particle, and how they change its chance to get through.",
    }),
    chart: canvas(chart, { label: "The chance to get through against the momentum: all diagrams together, and as many as there are so far. It is shaded where the series fails." }),
  },
  words: [
    "Parked: we don't understand this lab yet, so it stays out of QMKit until we do. Take nothing here as a result, least of all the loop.",
    STORY,
    "In quantum field theory a particle that crosses a wall can meet it once, twice, or any number of times on the way. Each number is one diagram, with an amplitude, and the amplitudes add up. Here they are arrows, laid head to tail, and their colour is their phase.",
    "The papers behind this lab are from the Australian National University: Zielinski, Simenel and McGlynn (2024) for spin 0, and Fleming and Simenel (2026) for spin ½. The numbers for the loop are our own, and nobody outside has checked them.",
  ],
  tell: (f, p) => {
    if (f.loop) {
      const { parts, a, M, mu, T2, bare } = f.loop;
      const story = mu === 0 ? "With no coupling there is no loop. Turn it up."
        : a > 0 && abs(parts.all) > 0.12 ? "Two walls hold the particle between them for a while when its wave fits. The loops shift the momentum at which it fits a little, and near the resonance a little shift makes a large difference."
          : p.loops === "all" ? "The wall changes the empty space beside it, and so it wears a cloud of the second particle. This changes the chance to get through most, but it also depends on how much of that particle the wall carries by itself. Here that is none for a weak wall."
            : p.loops === "lines" ? "φ has a cloud of its own. Between two meetings with the wall it is not a free particle, so this cloud counts too, and in our sums it works against the spreading of the wall. We don't understand yet why it is so large."
              : "φ gives off a second particle, meets the wall, and takes it back. So it can feel the wall before it gets there. The loops make the wall look stronger, and spread it over about the size of the cloud.";
      return {
        story,
        figure: [percent(T2), `gets through, ${percent(bare)} without loops`],
        bar: { value: T2, mark: bare },
        rows: [
          ["Loops with momenta up to", reach(f)],
          ["The loops change it by", change(parts.all)],
          ["As a stronger wall would", change(parts.stronger)],
          ["Because it is spread out", change(parts.spread)],
          ...(p.loops !== "wall" ? [["φ's own cloud", change(parts.lines)]] : []),
          ...(p.loops === "all" ? [["The wall's cloud", change(parts.cloud)]] : []),
          ["Size of the cloud", `${(1 / (1 + M)).toFixed(2)} ħ/mc`],
          ["µ² / 16π²", ((mu * mu) / (16 * PI * PI)).toFixed(3)],
        ],
      };
    }
    const thin = THIN.has(p.wall);
    const fails = f.grows > 1;
    const under = !thin && f.p < over(p.height);
    const story = f.n === 0 ? "The first diagram is a particle that never meets the wall. By itself it always gets through."
      : fails
        ? `${p.wall === "thin" ? "" : "In the long run "}${p.wall === "thin" ? "Each" : "each"} diagram is ${short(f.grows)} times as large as the one before, so the arrows run away and the sum never settles. But they turn round a point, and that point is the right answer. ${p.wall === "thin" ? "Three diagrams are enough to find it." : "A handful of diagrams is enough to find it."}`
        : p.wall === "thin" ? "Each arrow is turned by a quarter and is shorter than the last. The spiral closes in on the exact answer. Slow the particle down and it will stop doing that."
          : p.wall === "two" ? "Now a particle can also run back and forth between the walls. The arrows turn as the way between them gets longer, and when they line up, nearly everything gets through."
            : under ? "The particle has too little energy to pass over this wall. Still the diagrams add up, and to the wave that tunnels."
              : "The particle has enough energy to pass over the wall. The diagrams add up to that, and to the part of the wave that turns back.";
    const off = f.guess ? hypot(f.guess[0] - f.exact.T[0], f.guess[1] - f.exact.T[1]) : null;
    return {
      story,
      figure: [percent(f.T2), "gets through, all diagrams together"],
      bar: { value: f.T2, mark: size2(f.sum) <= 1 ? size2(f.sum) : null },
      rows: [
        [`Plain sum up to ${f.n}`, percentOver(size2(f.sum))],
        [`Continued from ${f.n}`, f.guess ? percentOver(size2(f.guess)) : "takes 2 or more"],
        ["It is off by", off === null ? "—" : off < 1e-9 ? "nothing to 9 digits" : short(off)],
        ["Each against the last", `${short(f.grows)} times`],
        ["The series fails", f.map.fails > 0 ? `below ${f.map.fails.toFixed(2)} mc` : "nowhere here"],
        ...(thin ? [] : [["Over the wall from", `${over(p.height).toFixed(2)} mc`]]),
      ],
    };
  },
  notes: [
    ["Units", "Momenta are in mc, lengths in ħ/mc, the particle's reduced Compton length, and energies in mc². For an electron ħ/mc is 0.39 picometres and mc² is 511 keV, so slow particles at soft walls, as in a tunnelling microscope, sit far down at the left end of the chart."],
    ["What a meeting is", "The wall stands still and is not a quantum field. It adds U(z) to the particle's mass squared for spin 0, and V(z) to its energy for spin ½. The diagram with n meetings has n crosses and n − 1 lines between them, and all momenta on those lines are summed over. For a thin wall of strength λ each meeting multiplies the amplitude by −iλ/2p, so the arrows are a geometric series and add up to 1/(1 + iλ/2p). This is the result of Zielinski, Simenel and McGlynn, arXiv:2405.11779 (Eur. Phys. J. C, 2024), and so is the one for two walls."],
    ["Where the series fails", "For a thin wall that is where λ is over 2p. For the others the lab finds it from how much the wave grows from one meeting to the next. The spin-½ block of height mc² and width ħ/mc fails below 1.118 mc, as Fleming and Simenel found, although a particle passes over it only from 1.73 mc on. In between it tunnels and the series still adds up."],
    ["The point it turns round", "Where the series fails, its sum has no value, but the function that it came from still has one: 1/(1 + x) is a number at x = 2 although 1 − 2 + 4 − 8 … is not. The dot, “continued from these”, is that function found from the diagrams so far alone, by Wynn's epsilon algorithm. For a geometric series it is exact once there are three terms."],
    ["Spin 0 and spin ½", "For spin 0 a wall that adds to the mass squared gives exactly Schrödinger's result at the same momentum, with U = 2mV/ħ². So this first part is not new physics but another way to the same place. With spin ½ and an electric wall it is Dirac's result. A thin wall is left out for spin ½, because its answer depends on how it was made thin. The height stops below 2mc², where a wall starts to make pairs and one particle is no longer enough."],
    ["The loop", "φ, the particle, couples to a second one, Φ, by −(µ/2)Φφ². Φ does not feel the wall. This is the model of the same authors' second paper, Eur. Phys. J. C 84, 967 (2024), arXiv:2406.18086, whose equation (22) has the loops round the wall. The paper has no numbers to compare with. Those here are our own, to first order in µ², for one and two thin walls."],
    ["A stronger wall and a wider one", "A loop round the wall does two things. A slow, long wave only notices that the wall is stronger, and nobody could tell that from a wall that was stronger to begin with. A faster one also notices that the wall is spread over about ħ/(m + M)c. The lab shows the two apart."],
    ["φ's own cloud", "A loop on φ's own line does nothing to a free particle. Between two meetings with the wall φ is not free, and in our sums such loops undo most of what the spreading does for a strong wall. We don't understand this yet. You can add them under Advanced, and also the cloud of Φ that the wall itself wears."],
    ["Checks", "The sums against the closed forms in the papers, for thin walls and for blocks, |T|² + |R|² = 1 for each of them, and the 1.118 above. The loops round the wall in three ways: these formulas, the textbook triangle diagram for a weak wall, and a lattice on which nothing is known in advance. They agree to 3 or 4 digits with the lattice and to 6 with the triangle, and the loops keep |T|² + |R|² = 1. No one outside has checked them."],
    ["Where it stops", "Diagrams with two loops are left out, so the loop is only good while its change is small. Above p² = (m + M)² − m² the wall can knock a Φ loose for good, and the slider stops just short of that. A coupling Φφ² has no lowest energy in the end, which does not show at one loop."],
  ],
});
/** A share that can be above 1, where a sum has gone wrong. */
function percentOver(v) {
  return v < 9.95 ? `${(100 * v).toFixed(1)}%` : `${short(v)}, where 1 is all`;
}
