// Atoms go one by one through a chain of Stern–Gerlach magnets, each turned to an angle of its own, by hand if you like, and land on a
// screen. In greys: only counts here.

import { qm } from "./kit/qm.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, percent, polyline } from "./kit/draw.js";
import { Globe } from "./kit/globe.js";
import { canvas } from "./kit/pictures.js";

const SPOT = 0.13; // how wide a spot is, against how far the outer ones are from the middle
const DOTS = 1200;
const FLIGHT = 2.4; // seconds that a drawn atom takes
const DRAWN = 3; // atoms drawn each second at most
export const BINS = 45;
const EDGE = 1.6;
const radians = (v) => (v * Math.PI) / 180;
const degrees = (v) => `${Math.round(v) < 0 ? "−" : ""}${Math.abs(Math.round(v))}°`;
const SPINS = { half: 0.5, one: 1 };
const NAMES = ["first", "second", "third"]; // the settings that hold the magnets' angles
const STEP = 5; // degrees that a magnet turns by at a time
/** The angle between two directions, from 0 to 180°. */
const apart = (a, b) => Math.abs(within(a - b));
/** The same direction as an angle above −180° and up to 180°. */
export const within = (v) => 180 - ((((180 - v) % 360) + 360) % 360);

/** The magnets of a chain: their angles, and what is done with the beams between them. Without its angle the first one stands upright. */
function chainOf({ chain, first = 0, second, third, middle }) {
  const angles = [first, second, third].slice(0, chain).map(radians);
  return angles.map((angle, i) => ({ angle, after: i === chain - 1 ? "screen" : i === 0 ? "keep" : middle }));
}
/**
 * For a spin j: the chance that an atom gets through each selection, and where the last magnet sends those that do, from the upper spot down.
 * Beams that are kept apart, or looked at, count by their chances. Beams that come together again unseen leave the state as it was.
 */
export function chances(params) {
  const j = SPINS[params.atoms];
  const n = 2 * j + 1;
  const magnets = chainOf(params);
  const turn = (from, to) => qm.spin.rotation({ j, angle: to - from }).map((v) => v * v); // chances to go from beam m (column) to m′ (row)
  let state = null; // chances of the beams of the magnet at `at`, or null for atoms fresh from the oven
  let at = 0;
  let through = 1;
  const passed = [];
  const fans = []; // how the atoms that reach each magnet divide there
  const spread = (angle) => {
    if (!state) return new Array(n).fill(1 / n);
    const d = turn(at, angle);
    return state.map((_, row) => state.reduce((s, p, column) => s + p * d[row * n + column], 0));
  };
  for (const { angle, after } of magnets) {
    const beams = spread(angle);
    fans.push(beams);
    if (after === "screen") return { beams, through, passed, fans };
    if (after === "rejoin") {
      passed.push(1);
      continue;
    }
    if (after === "look") {
      passed.push(1);
      state = beams;
    } else {
      passed.push(beams[0]);
      through *= beams[0];
      state = beams.map((_, i) => (i ? 0 : 1));
    }
    at = angle;
  }
  throw new Error("a chain ends at a screen");
}

const FAN = [1, 0.6, 0.2, -0.2, -0.6, -1]; // the beams that stand for a smear
const along = (angle) => [-Math.sin(angle), Math.cos(angle)]; // across the beam: y, then z. A magnet at 90° leans to the right for an atom
const normal = (random) => Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());

/** What little classical magnets would do, from points spread evenly over the sphere: the share that gets through, and where those land. */
function classical(params) {
  const magnets = chainOf(params);
  const points = 40000;
  const bins = new Array(BINS).fill(0);
  const fans = magnets.map(() => new Array(FAN.length).fill(0));
  let [through, upper] = [0, 0];
  for (let i = 0; i < points; i++) {
    const z = 1 - (2 * i + 1) / points;
    const phi = i * Math.PI * (3 - Math.sqrt(5));
    const s = [Math.sqrt(1 - z * z) * Math.cos(phi), z];
    const lean = ({ angle }) => s[0] * along(angle)[0] + s[1] * along(angle)[1];
    const gone = magnets.findIndex((m) => m.after === "keep" && lean(m) <= 0);
    magnets.slice(0, gone < 0 ? magnets.length : gone + 1).forEach((m, k) => fans[k][Math.min(FAN.length - 1, Math.floor(((1 - lean(m)) / 2) * FAN.length))]++);
    if (gone >= 0) continue;
    through++;
    const u = lean(magnets.at(-1));
    if (u > 0) upper++;
    bins[Math.floor(((u + EDGE) / (2 * EDGE)) * BINS)]++;
  }
  return { through: through / points, upper: upper / Math.max(through, 1), density: bins.map((v) => v / Math.max(through, 1)), fans: fans.map((f) => f.map((v) => v / Math.max(f.reduce((a, b) => a + b), 1))) };
}

export class Beam {
  t = 0;
  n = 0;
  landed = 0;
  upper = 0;
  dots = [];
  latest = [];
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.params = params;
    this.magnets = chainOf(params);
    this.j = SPINS[params.atoms] ?? null;
    this.bins = new Array(BINS).fill(0);
    if (this.j === null) this.smear = classical(params);
    else {
      this.odds = chances(params);
      this.spots = this.odds.beams.map(() => 0);
      this.turns = new Map();
    }
    this.#pace();
  }
  #pace() {
    this.every = Math.max(1, Math.ceil(this.params.rate / DRAWN));
  }
  set(params, changed) {
    if (changed.some((k) => k !== "rate")) return false;
    this.params = params;
    this.#pace();
    return true;
  }
  #turn(angle) {
    if (!this.turns.has(angle)) this.turns.set(angle, qm.spin.rotation({ j: this.j, angle }).map((v) => v * v));
    return this.turns.get(angle);
  }
  /** One atom's way: where each magnet sends it, from 1 for the upper beam to −1, with null for both at once. It ends early at a stop. */
  #fly() {
    const { random, magnets, j } = this;
    const way = [];
    if (j === null) {
      const z = 2 * random() - 1;
      const phi = 2 * Math.PI * random();
      const s = [Math.sqrt(1 - z * z) * Math.cos(phi), z];
      for (const { angle, after } of magnets) {
        const [a, b] = along(angle);
        way.push(s[0] * a + s[1] * b);
        if (after === "keep" && way.at(-1) <= 0) break;
      }
      return way;
    }
    const n = 2 * j + 1;
    let [state, at] = [Math.floor(random() * n), null];
    for (const { angle, after } of magnets) {
      if (after === "rejoin") {
        way.push(null);
        continue;
      }
      if (at !== null) {
        const d = this.#turn(angle - at);
        let u = random();
        let row = 0;
        while (row < n - 1 && (u -= d[row * n + state]) >= 0) row++;
        state = row;
      }
      at = angle;
      way.push(1 - state / j);
      if (after === "keep" && state > 0) break;
    }
    return way;
  }
  advance(by) {
    this.t += by;
    const { random, magnets } = this;
    const { spot = SPOT } = this.params;
    while (this.n < Math.floor(this.t + 1e-6)) {
      this.n++;
      const way = this.#fly();
      if (way.length === magnets.length) {
        const u = way.at(-1);
        const [a, b] = along(magnets.at(-1).angle);
        const [p, q] = [u + spot * normal(random), spot * normal(random)]; // along the last magnet, and across it
        this.landed++;
        if (this.spots) this.spots[Math.round((1 - u) * this.j)]++;
        if (u > (this.j === null ? 0 : 0.99)) this.upper++;
        const bin = Math.floor(((p + EDGE) / (2 * EDGE)) * BINS);
        if (bin >= 0 && bin < BINS) this.bins[bin]++;
        this.dots.push([p * a - q * b, p * b + q * a]);
        if (this.dots.length > 2 * DOTS) this.dots.splice(0, DOTS);
      }
      if (this.n % this.every === 0) this.latest = [...this.latest.slice(-7), { n: this.n, way }];
    }
  }
  frame() {
    const { n, landed, upper, dots, latest, bins, spots, odds, smear, j } = this;
    const share = landed ? upper / landed : null;
    const mean = (upper + 1) / (landed + 2);
    const { through } = smear ?? odds;
    const { spot = SPOT } = this.params;
    const none = through < 1e-12; // a second magnet upside down lets nothing on to the third, and then there is nothing to expect of it
    const shape = Array.from({ length: BINS }, (_, i) => {
      const u = -EDGE + ((i + 0.5) * 2 * EDGE) / BINS;
      const bump = (v) => Math.exp(-(((u - v) / spot) ** 2) / 2) / (spot * Math.sqrt(2 * Math.PI));
      if (none) return 0;
      return j === null
        ? smear.density.reduce((s, v, k) => s + v * bump(-EDGE + ((k + 0.5) * 2 * EDGE) / BINS), 0)
        : odds.beams.reduce((s, v, k) => s + v * bump(1 - k / j), 0);
    });
    return {
      n, landed, share, error: Math.sqrt((mean * (1 - mean)) / (landed + 3)), dots: dots.slice(-DOTS), latest, bins: bins.slice(), shape, spots: spots ? spots.slice() : null,
      expected: none ? null : j === null ? smear.upper : odds.beams[0], through, beams: j === null ? null : odds.beams, passed: odds?.passed ?? null, fans: (smear ?? odds).fans,
    };
  }
}

// --- hands ------------------------------------------------------------------------------------------------------------------------------
const EDGEWISE = 0.35; // seen more from the side than this, a magnet turns as if it were seen from here

/** Whether a point lies within the outline that a rubber band would make round some others. */
function inside([x, y], points) {
  const angles = points.map(([a, b]) => Math.atan2(b - y, a - x)).sort((a, b) => a - b);
  return angles.every((v, i) => (i ? v - angles[i - 1] : v - angles.at(-1) + 2 * Math.PI) < Math.PI);
}
/** Which magnet is at a point of the picture, or null: one whose knob is near, or else the one in front of those that cover it. */
function magnetAt({ eye, middle, stands }, { x, y, touch }) {
  const put = (a, [b, c]) => eye.put([a - middle, b, c]);
  const knobs = stands.map((s, i) => {
    const [a, b] = put(nearEnd(eye, s), round(s, s.angle, RING));
    return { i, off: Math.hypot(a - x, b - y) };
  }).sort((a, b) => a.off - b.off);
  if (knobs[0].off < (touch ? 24 : 14)) return knobs[0].i;
  const covering = stands.map((s, i) => i).filter((i) => {
    const s = stands[i];
    return inside([x, y], [...NORTH, ...SOUTH].flatMap((p) => [s.x0, s.x0 + lengthOf(s)].map((a) => put(a, onFace(s, p)))));
  });
  return (eye.back[0] > 0 ? covering.at(-1) : covering[0]) ?? null;
}
/** The angle round a magnet's axis that a point of the picture stands for, or null too near the axis to tell. */
function angleAt({ eye, middle, stands }, i, { x, y }) {
  const s = stands[i];
  const [a, b] = eye.put([nearEnd(eye, s) - middle, ...s.from]);
  if (Math.hypot(x - a, y - b) < 0.15 * eye.radius) return null;
  const side = Math.abs(eye.right[1]) < EDGEWISE ? (eye.right[1] > 0 ? EDGEWISE : -EDGEWISE) : eye.right[1];
  const across = (x - a) / side;
  const up = (b - y - eye.up[1] * across) / eye.up[2];
  return (Math.atan2(-across, up) * 180) / Math.PI;
}
/** `steps` of 5° on from an angle, on the marks. */
const onward = (angle, steps) => within(STEP * Math.round(angle / STEP + steps));

/** A press on a magnet takes hold of it, and it follows the hand round. Anywhere else, a drag turns the view. */
const hand = {
  down(p, { params, keep }) {
    if (!keep.scene) return false;
    const i = magnetAt(keep.scene, p);
    if (i === null) return false;
    delete keep.pick;
    keep.held = { i, start: params[NAMES[i]], round: 0, last: angleAt(keep.scene, i, p) };
    return true;
  },
  move(p, { params, keep }, view) {
    const { held } = keep;
    if (!held || held.i >= keep.scene.stands.length) return false;
    const now = angleAt(keep.scene, held.i, p);
    if (now === null) return false;
    held.round += within(now - (held.last ?? now));
    held.last = now;
    const steps = Math.round(held.round / STEP);
    if (!steps && !held.moved) return false;
    held.moved = keep.used = true;
    const to = onward(held.start, steps);
    if (to !== params[NAMES[held.i]]) view.set({ [NAMES[held.i]]: to });
    return true;
  },
  up(p, { keep }) {
    delete keep.held;
    keep.over = p.touch || !keep.scene ? null : magnetAt(keep.scene, p);
    return true;
  },
  cancel(p, { keep }) {
    delete keep.held;
    keep.over = null;
    return true;
  },
  over(p, { keep }) {
    const i = keep.scene ? magnetAt(keep.scene, p) : null;
    if (i === (keep.over ?? null)) return false;
    keep.over = i;
    return true;
  },
  leave(p, { keep }) {
    if (keep.pick === undefined && (keep.over ?? null) === null) return false;
    delete keep.pick;
    keep.over = null;
    return true;
  },
  key(name, { params, keep }, view) {
    const i = ["1", "2", "3"].indexOf(name);
    const by = { ArrowLeft: -1, ArrowRight: 1 }[name];
    if (i >= 0 && i < params.chain) keep.pick = i;
    else if (keep.pick === undefined || keep.pick >= params.chain) return false;
    else if (name === "Escape") delete keep.pick;
    else if (by) {
      keep.used = true;
      view.set({ [NAMES[keep.pick]]: onward(params[NAMES[keep.pick]], by) });
    } else return false;
    return true;
  },
};

// --- the demo ----------------------------------------------------------------------------------------------------------------------------
const three = (p) => p.chain === 3;
export default define({
  name: "stern-gerlach",
  title: "Stern–Gerlach",
  thumb: { from: 20, to: 6000, log: true, hold: 1, width: 620 },
  line: "A magnet splits a beam of atoms in two, and a second one makes them forget it.",
  params: {
    atoms: choice("Atoms", [["half", "Silver, spin $\\tfrac12$"], ["one", "Metastable helium, spin 1"], ["classical", "Little classical magnets"]], "half"),
    chain: choice("Magnets", [[1, "One"], [2, "Two"], [3, "Three"]], 3),
    first: range("Angle of the first", [-180, 180, STEP], 0, { text: degrees }),
    second: range("Angle of the second", [-180, 180, STEP], 90, { text: degrees, off: (p) => p.chain < 2 }),
    middle: choice("After the second", [["keep", "Keep its upper beam"], ["rejoin", "Bring its beams together"], ["look", "Look, then together"]], "keep", { off: (p) => !three(p) }),
    third: range("Angle of the third", [-180, 180, STEP], 0, { text: degrees, off: (p) => !three(p) }),
    rate: choice("Atoms each second", [[4, "4"], [100, "100"], [4000, "4,000"]], 100),
    spot: range("Width of a spot on the screen", [0.04, 0.5, 0.01], SPOT, { advanced: true, text: (v) => `${Math.round(100 * v)}% of the way out`, note: "Wide enough, and the separate beams look like one smear." }),
  },
  presets: { "1922": { atoms: "half", chain: 1, first: 0 }, "Scramble it": { atoms: "half", chain: 3, first: 0, second: 90, third: 0, middle: "keep" }, "Undo it": { atoms: "half", chain: 3, first: 0, second: 90, third: 0, middle: "rejoin" } },
  clock: { unit: "atoms", step: 1, pace: (p) => p.rate },
  still: 4000,
  simulate: (p, more) => new Beam(p, more),
  readings: ({ n, landed, share, error, expected, through }) => ({ n, landed, share, error, expected, through }),

  pictures: {
    stage: canvas(draw, {
      home: () => ({ yaw: -0.5, pitch: 0.3 }),
      low: -0.3,
      high: 1.2,
      hand,
      hint: null,
      label: "A beam of atoms goes through a row of magnets, each turned to its own angle, and splits at each. The atoms leave separate spots on a screen at the end. Arrow keys turn the view. Press 1, 2 or 3 to take hold of a magnet: the left and right arrow keys then turn it, and Escape lets go.",
    }),
    chart: canvas(chart, { label: "Atoms counted along the direction of the last magnet, in separate peaks" }),
  },

  sound: {
    says: "Each drawn atom sounds as it reaches the screen: high for the upper spot, low for the lower one, and nothing in between. Little classical magnets would land at every pitch. Atoms that are stopped on the way are silent.",
    hear: ({ frame, params, t }, was) => frame.latest.flatMap(({ n, way }) => {
      const at = n + FLIGHT * params.rate;
      if (way.length < params.chain || at <= was.t || at > t) return [];
      return [{ pitch: 440 * 2 ** (0.8 * way.at(-1)), seconds: 0.4, loud: 0.2, t: at }];
    }),
  },
  words: [STORY, "A magnet with a pointed pole pulls an atom up or down by how its spin stands along that magnet. Whatever its angle, it never finds anything in between. Drag a magnet round to ask along another direction."],
  tell: ({ n, landed, share, error, expected, through }, p) => {
    const upper = p.atoms === "classical" ? "upper half" : "upper spot";
    const again = apart(p.second, p.first); // 0 or 180° if the second magnet asks what the first one did
    const same = apart(p.third, p.first) < 1e-9;
    const parallel = again < 1e-9 || again > 180 - 1e-9;
    return {
      story: p.atoms === "classical"
        ? p.chain === 1
          ? "This is what was expected before 1922. Little magnets that point every way are pulled by every amount, and smear out evenly from one end to the other."
          : "Classical magnets keep their direction. Sorting them by one magnet and then by another narrows down where they point, and nothing learned at the first is ever lost at the second."
        : p.chain === 1
          ? p.atoms === "half"
            ? "The beam comes out in two, with nothing in between. Stern and Gerlach saw this in 1922, before anyone knew that electrons have spin. Turn the magnet and the spots turn with it, still half and half."
            : "Metastable helium has spin 1, so its beam splits in three: one pulled each way, and one not pulled at all. Turn the magnet and the spots turn with it."
          : p.chain === 2
            ? "Only the upper beam of the first magnet goes on. The second one splits it again, unless both stand at the same angle. How the atoms divide depends only on the angle between the two."
            : p.middle === "keep"
              ? same
                ? `Every atom here was in the upper beam of the first magnet, and the third stands at the same angle. After ${again < 1e-9 ? "a second one at that angle too they all still are" : parallel ? "a second one turned right round none is left to ask" : "the second one some are found in the lower beam. Asking along another direction has made them forget the first answer"}.`
                : "Each magnet asks along its own direction, and the last answer is the only one that an atom still has."
              : p.middle === "rejoin"
                ? "The second magnet splits the beam and brings it together again, and nothing tells which way an atom took. Then it is as if that magnet were not there, and the first answer still stands."
                : parallel
                  ? "Something notes which way each atom took at the second magnet. But that magnet stands along the first, so it asks what was already known, and nothing is forgotten. Turn it, and the note begins to matter."
                  : "The beams come together just as before, but now something noted which way each atom took. That alone is enough to make it forget, though nothing was blocked.",
      figure: [share === null ? "–" : percent(share), share === null ? (expected === null ? "none get as far as the screen" : `in the ${upper}, once some land`) : `of those that land are in the ${upper}, ± ${(100 * error).toFixed(1)}%`],
      key: `Atoms counted along the last magnet. Line: expected. ${p.atoms === "classical" ? "" : "A classical magnet would fill the space between."}`,
      rows: [
        [`Expected in the ${upper}`, expected === null ? "–" : percent(expected)],
        ["Expected to reach the screen", percent(through)],
        ["Atoms sent", count(n)],
        ["Atoms on the screen", count(landed)],
      ],
    };
  },
  leavesOut: "An atom's way through a magnet is not worked out from the magnet's field: it goes to its beam by the chances, and the width of a spot is a setting. That is right where the beams come well apart. Atoms whose spin flips because the field changes too fast are left out.",
  notes: [
    ["The chances", "An atom that left one magnet in a given beam goes to each beam of the next with the square of an element of the rotation matrix for the angle between them. For spin $\\tfrac12$ that is $\\cos^2(\\theta/2)$ for the same beam. Each atom's way is drawn from these chances, magnet by magnet."],
    ["The atoms", "A silver atom has one outer electron, and its spin $\\tfrac12$ is all that the magnet feels. Metastable helium, the $2^3S_1$ state used in experiments with single atoms, has spin 1. From the oven they come unpolarised: every beam of the first magnet is equally full, however that magnet is turned."],
    ["Turning the magnets", "Drag a magnet in the picture, or use the sliders. Angles are from upright, clockwise as an atom flying along sees them, in steps of 5°. A magnet's upper beam is the one towards its pointed pole, also when the magnet is upside down. Only the angles between magnets matter to the shares, so turning them all together turns the spots and nothing else. Every turn starts the count again: atoms from two settings are never added up."],
    ["The picture", "The beams are drawn far wider apart than they are: Stern and Gerlach's were 0.2 mm apart. The magnets are ideal, and the way between them turns no spin. The classical magnets are imagined to keep their direction in flight; real ones would also turn round the field."],
  ],
});

// --- the scene -------------------------------------------------------------------------------------------------------------------------
const LONG = 1.3; // of a magnet
const DRIFT = 1.45; // from its end to the next stop
const WIDE = 0.62; // how far the outer beams have moved by then
/** Where everything stands along the beam. A kept beam goes on where it is, so later magnets stand a little to its side. */
function layout(params) {
  let x = 1.1;
  let at = [0, 0];
  const stands = chainOf(params).map(({ angle, after }) => {
    const n = along(angle);
    const it = { angle, after, n, from: at, x0: x, x1: x + LONG + DRIFT };
    if (after === "keep") at = [at[0] + WIDE * n[0], at[1] + WIDE * n[1]];
    x = it.x1 + (after === "screen" ? 0 : 0.35);
    return it;
  });
  return { stands, end: x };
}
/** How far a beam has moved aside, as a share, at a share s of the way from a magnet's front to the next stop. */
const aside = (s, after) => {
  if (after === "rejoin" || after === "look") return 0.75 * Math.sin(Math.PI * Math.min(s, 1)) ** 2;
  const a = LONG / (LONG + DRIFT);
  return s < a ? (s * s) / (a * (2 - a)) : (2 * s - a) / (2 - a);
};
const RING = 1.28; // the radius of the ring that a magnet is turned by
const NORTH = [[-0.3, 1.02], [0.3, 1.02], [0.3, 0.76], [0, 0.46], [-0.3, 0.76]];
const SOUTH = [[-0.3, -1.02], [0.3, -1.02], [0.3, -0.5], [0.14, -0.5], [0, -0.68], [-0.14, -0.5], [-0.3, -0.5]];

const lengthOf = (s) => (s.after === "rejoin" || s.after === "look" ? LONG + DRIFT - 0.1 : LONG);
/** A point of a magnet's pole, across it and along it, as y and z. */
const onFace = ({ n, from }, [p, q]) => [from[0] + p * n[1] + q * n[0], from[1] - p * n[0] + q * n[1]];
/** The point at an angle on a circle round a magnet, as y and z. */
const round = ({ from }, angle, r) => [from[0] + r * along(angle)[0], from[1] + r * along(angle)[1]];
/** The end of a magnet that is nearer to whoever looks. */
const nearEnd = (eye, s) => (eye.back[0] > 0 ? s.x0 + lengthOf(s) : s.x0);

function draw(c, { frame, params, t, angle, theme, w, h, still, room, hands, keep }) {
  const { latest, dots, fans } = frame;
  const small = w < 620;
  const stacked = w < 1.25 * h;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 12 - room;
  const side = stacked ? Math.min(w * 0.62, bottom * (hands ? 0.36 : 0.42)) : Math.min(bottom - 52, w * 0.27);
  const box = { x: stacked ? (w - side) / 2 : w - gutter - side, y: stacked ? bottom - side - 4 : (bottom - side) / 2 + 12 };
  const { stands, end } = layout(params);
  const place = [gutter, hands ? 30 : 10, (stacked ? w : box.x - 18) - gutter, (stacked ? box.y - 34 : bottom) - (hands ? 16 : 0)]; // words above, angles below

  // Turned and moved so that the whole row fits. Where the magnets can be turned by hand it fits however they stand, or everything would
  // shift under the hand that turns one.
  const middle = end / 2;
  const D = 1.02; // half the screen
  const last = stands.at(-1);
  const corners = [[-D, -D], [D, -D], [D, D], [-D, D]].map(([y, z]) => [end, last.from[0] + y, last.from[1] + z]);
  const points = [[-0.3, -0.3, 0]];
  let far = 0; // how far aside the beam can be by then, whichever way the magnets stand
  const ways = Array.from({ length: 24 }, (_, i) => along((i * Math.PI) / 12));
  for (const s of stands) {
    for (const x of [s.x0, s.x0 + LONG]) {
      if (hands) points.push(...ways.map(([y, z]) => [x, (far + RING) * y, (far + RING) * z]));
      else for (const y of [-1.05, 1.05]) for (const z of [-1.4, 1.05]) points.push([x, s.from[0] + y, s.from[1] + z]);
    }
    if (hands && s === last) for (const [y, z] of ways) for (const a of [-D, D]) for (const b of [-D, D]) points.push([end, far * y + a, far * z + b]);
    if (s.after === "keep") far += WIDE;
  }
  if (!hands) points.push(...corners);
  const flat = new Globe(angle, [0, 0], 1);
  const seen = points.map(([x, y, z]) => flat.put([x - middle, y, z]));
  const [xs, ys] = [0, 1].map((k) => [Math.min(...seen.map((p) => p[k])), Math.max(...seen.map((p) => p[k]))]);
  const scale = Math.min((place[2] - place[0]) / (xs[1] - xs[0]), (place[3] - place[1]) / (ys[1] - ys[0]));
  const eye = new Globe(angle, [(place[0] + place[2]) / 2 - (scale * (xs[0] + xs[1])) / 2, (place[1] + place[3]) / 2 - (scale * (ys[0] + ys[1])) / 2], scale);
  const put = (x, y, z) => eye.put([x - middle, y, z]);
  const face = (corners, fill, edge) => {
    c.beginPath();
    corners.forEach((p, i) => c[i ? "lineTo" : "moveTo"](...put(...p)));
    c.closePath();
    if (fill) {
      c.fillStyle = theme.veil(fill);
      c.fill();
    }
    if (edge) {
      c.strokeStyle = theme.veil(edge);
      c.lineWidth = 1;
      c.stroke();
    }
  };
  const beam = (path, strength) => {
    const line = path.map((p) => put(...p));
    for (const [width, a] of [[8, 0.09], [4, 0.2], [1.6, 0.85]]) polyline(c, line, theme.veil(a * strength), small ? 0.7 * width : width);
  };
  const steps = Array.from({ length: 25 }, (_, i) => i / 24);
  const way = (s, u) => steps.map((v) => {
    const off = WIDE * u * aside(v, s.after);
    return [s.x0 + v * (s.x1 - s.x0), s.from[0] + off * s.n[0], s.from[1] + off * s.n[1]];
  });
  const pole = (s, outline) => {
    const at = (p, x) => [x, ...onFace(s, p)];
    const long = lengthOf(s);
    outline.forEach((p, i) => {
      const q = outline[(i + 1) % outline.length];
      face([at(p, s.x0), at(q, s.x0), at(q, s.x0 + long), at(p, s.x0 + long)], 0.045, 0.3);
    });
    for (const x of [s.x0, s.x0 + long]) face(outline.map((p) => at(p, x)), 0.08, 0.6);
  };

  // The screen at the end, behind everything.
  face(corners, 0.05, 0.45);
  const every = Math.ceil(dots.length / 260);
  dots.forEach(([y, z], i) => i % every === 0 && Math.max(Math.abs(y), Math.abs(z)) * WIDE < D && disc(c, ...put(end, last.from[0] + WIDE * y, last.from[1] + WIDE * z), small ? 0.8 : 1.3, theme.veil(0.6)));

  // The oven, and the beams with the magnets they run through.
  const levels = params.atoms === "half" ? [1, -1] : params.atoms === "one" ? [1, 0, -1] : FAN;
  face([[-0.3, -0.22, -0.22], [-0.3, 0.22, -0.22], [-0.3, 0.22, 0.22], [-0.3, -0.22, 0.22]], 0.12, 0.5);
  face([[0, -0.22, -0.22], [0, 0.22, -0.22], [0, 0.22, 0.22], [0, -0.22, 0.22]], 0.2, 0.7);
  for (const [y, z] of [[-0.22, -0.22], [0.22, -0.22], [0.22, 0.22], [-0.22, 0.22]]) polyline(c, [put(-0.3, y, z), put(0, y, z)], theme.veil(0.5), 1);
  beam([[0, 0, 0], [stands[0].x0, 0, 0]], 1);
  let strength = 1;
  stands.forEach((s, i) => {
    pole(s, SOUTH);
    levels.forEach((u, k) => {
      const share = fans[i][k] * levels.length;
      const path = way(s, u);
      if (share > 0.004 && strength) beam(path, Math.min(1, strength * (params.atoms === "classical" ? 0.45 : 1) * Math.sqrt(share)));
      if (s.after === "keep" && (params.atoms === "classical" ? u < 0 : k > 0)) { // a stop
        const [x, y, z] = path.at(-1);
        face([[x, y - 0.17, z - 0.17], [x, y + 0.17, z - 0.17], [x, y + 0.17, z + 0.17], [x, y - 0.17, z + 0.17]], 0.4, 0.8);
      }
      if (s.after === "look") disc(c, ...put(...path[12]), small ? 4 : 7, null, theme.strong, 1.5);
    });
    pole(s, NORTH);
    const next = stands[i + 1];
    strength *= s.after === "keep" && levels.every((u, k) => !(params.atoms === "classical" ? u > 0 : k === 0) || fans[i][k] < 1e-12) ? 0 : 0.85;
    if (next && strength) beam([[s.x1, ...next.from], [next.x0, ...next.from]], strength);
    c.font = `${small ? 11 : 13}px ${SANS}`;
    c.fillStyle = theme.soft;
    c.textAlign = "center";
    c.textBaseline = "middle";
    if (!hands) c.fillText(degrees((s.angle * 180) / Math.PI), ...put(s.x0 + LONG / 2, s.from[0], s.from[1] - 1.28));
  });

  // What a hand can take hold of: a ring round the near end of each magnet, with a knob at its pointed pole.
  if (hands) {
    keep.scene = { eye, middle, stands, small };
    const mine = keep.held?.i ?? keep.over ?? keep.pick;
    stands.forEach((s, i) => {
      const hot = i === mine;
      const x = nearEnd(eye, s);
      const ring = (from, to, r = RING) => Array.from({ length: 73 }, (_, k) => put(x, ...round(s, from + ((to - from) * k) / 72, r)));
      polyline(c, ring(0, 2 * Math.PI), theme.veil(hot ? 0.5 : 0.22), 1);
      polyline(c, [put(x, ...round(s, 0, RING - 0.07)), put(x, ...round(s, 0, RING + 0.07))], theme.veil(0.6), 1); // upright
      polyline(c, [put(x, ...round(s, s.angle, 1.02)), put(x, ...round(s, s.angle, RING))], theme.veil(hot ? 0.9 : 0.6), 1.5);
      for (const way of [-1, 1]) { // arrows both ways round
        const tip = s.angle + 0.5 * way;
        polyline(c, ring(s.angle + 0.2 * way, tip), theme.veil(hot ? 1 : 0.7), 2);
        polyline(c, [[tip - 0.13 * way, RING - 0.09], [tip, RING], [tip - 0.13 * way, RING + 0.09]].map(([a, r]) => put(x, ...round(s, a, r))), theme.veil(hot ? 1 : 0.7), 2);
      }
      disc(c, ...put(x, ...round(s, s.angle, RING)), (small ? 5 : 6.5) + (hot ? 1.5 : 0), hot ? theme.strong : theme.paper, theme.strong, 2);
      c.font = `${small ? 11 : 13}px ${SANS}`;
      c.fillStyle = hot ? theme.ink : theme.soft;
      const [px, py] = put(x, s.from[0], s.from[1] - RING);
      c.fillText(degrees((s.angle * 180) / Math.PI), px, py + 17);
    });
    const words = keep.pick !== undefined ? `The ${NAMES[keep.pick]} magnet: ← and → turn it, Escape lets go` : keep.used ? "" : "Drag a magnet to turn it";
    c.font = `13px ${SANS}`;
    c.fillStyle = theme.ink;
    c.textAlign = "left";
    if (words) c.fillText(words, gutter, 18);
  }

  // Single atoms on their way.
  if (!still) {
    for (const { n, way: turns } of latest) {
      const s = (t - n) / params.rate / FLIGHT;
      if (s < 0 || s > 1) continue;
      const x = s * end;
      const k = stands.findIndex((it) => x < it.x1 + (it.after === "screen" ? 1 : 0.35));
      if (k < 0 || k >= turns.length) continue;
      const it = stands[k];
      const v = (x - it.x0) / (it.x1 - it.x0);
      if (v > 1 && it.after === "keep" && turns[k] < 0.99 && params.atoms !== "classical") continue;
      const blob = (u, a) => {
        const off = v < 0 ? 0 : WIDE * u * aside(Math.min(v, 1), it.after);
        disc(c, ...put(x, it.from[0] + off * it.n[0], it.from[1] + off * it.n[1]), small ? 3 : 5, theme.veil(a));
      };
      if (turns[k] === null && v > 0 && v < 1) for (const u of levels) blob(u, 0.55);
      else blob(turns[k] ?? 0, 1);
    }
  }

  // The screen, seen by an atom that is about to hit it.
  c.strokeStyle = theme.rule;
  c.lineWidth = 1;
  c.strokeRect(box.x, box.y, side, side);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.fillText(side > 130 ? "The screen, face on" : "The screen", box.x, box.y - 9);
  const [mx, my, k] = [box.x + side / 2, box.y + side / 2, side / (2 * EDGE)];
  const [a, b] = last.n;
  polyline(c, [[mx + 1.5 * k * a, my + 1.5 * k * b], [mx - 1.5 * k * a, my - 1.5 * k * b]], theme.line, 1, [4, 5]);
  const r = small ? 1 : 1.5;
  for (const [y, z] of dots) if (Math.max(Math.abs(y), Math.abs(z)) < EDGE - 0.03) disc(c, mx - k * y, my - k * z, r, theme.veil(0.55));
}

function chart(c, { frame: { bins, shape, landed }, w, h, theme }) {
  const base = h - 4;
  const wide = (2 * EDGE) / BINS;
  const expected = shape.map((v) => v * wide * landed);
  const top = Math.max(...expected, ...bins, 1) * 1.05;
  const cell = w / BINS;
  const y = (v) => base - (v / top) * (h - 10);
  c.fillStyle = theme.bar;
  bins.forEach((v, i) => c.fillRect(i * cell + 0.5, y(v), cell - 1, base - y(v)));
  polyline(c, shape.map((v, i) => [(i + 0.5) * cell, landed ? y(expected[i]) : base - (v / (Math.max(...shape, 1e-9) * 1.05)) * (h - 10)]), theme.strong, 1.5);
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
}
