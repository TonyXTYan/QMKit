// Fermions beside bosons: a few atoms on the levels of a trap, two whole clouds that are cooled together, and two gases that push or pull each other. Two colours
// tell the two kinds of atom apart, and stand for no phase.

import { axes, even, power } from "./kit/axes.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { count, disc, percent, pixels, polyline, signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { qm } from "./kit/qm.js";
import { above, bosons, fermions, heat, means } from "./parts/fillings.js";
import { BOHR, atoms, fieldFor, pairs } from "./parts/isotopes.js";
import { between, through, trapped } from "./parts/mixture.js";

const { hbar: HBAR, kB: BOLTZMANN } = qm.units.SI;
export const MOST = 24; // atoms of each kind on the levels
const COLDEST = 0.05; // of the Fermi temperature, where a cooling ends
const PATH = 24; // steps in which the force between two gases is switched on, for the other picture
const NX = 176;

const pairOf = (p) => pairs[p.pair];
const spins = (p) => pairOf(p).first === pairOf(p).second;
const metres = (a) => a * BOHR;
const upper = (text) => text[0].toUpperCase() + text.slice(1);

/** The two kinds in their trap. Both feel the same potential, so the heavier one swings more slowly. */
export function kindsOf(p) {
  const { first, second } = pairOf(p);
  const radial = 2 * Math.PI * p.across;
  const kind = (id, n, a) => {
    const { m = null, mass = m, fermion, name } = atoms[id];
    const slower = Math.sqrt(atoms[first].mass / mass);
    const trap = { atoms: n, axial: p.shape * radial * slower, radial: radial * slower, m: mass, hbar: HBAR };
    return { id, name, fermion, mass, n, gas: fermion ? qm.fermi.trap(trap) : qm.condensate.trap({ ...trap, a }) };
  };
  return [kind(first, p.fermions), kind(second, p.partners, metres(p.own))];
}
/** The forces between two gases in the units of parts/mixture.js, with those units. */
export function forcesOf(p, [one, two] = kindsOf(p)) {
  const E = one.gas.EF;
  const k = Math.sqrt(2 * one.mass * E) / HBAR;
  const density = k ** 3 / (6 * Math.PI ** 2);
  const pulled = (one.mass * two.mass) / (one.mass + two.mass);
  return {
    ratio: two.n / one.n, k, density, E, edge: one.gas.edge(),
    b: two.fermion ? null : (((4 * Math.PI * HBAR ** 2 * metres(p.own)) / two.mass) * density) / E,
    c: (((2 * Math.PI * HBAR ** 2 * metres(p.between)) / pulled) * density) / E,
  };
}
/** A gas's mean energy for each atom over kT_F of the fermions, where nothing but the trap acts on it. */
export function energyOf({ gas, fermion }, kT) {
  if (fermion) return gas.energy(kT / gas.EF);
  const t = kT / gas.kTc;
  if (t < 1e-6) return 0;
  const { polylog } = qm.condensate;
  return t <= 1 ? 3 * kT * t ** 3 * (polylog(4, 1) / polylog(3, 1)) : (3 * kT * polylog(4, gas.fugacity(t))) / polylog(3, gas.fugacity(t));
}

const grid = (n, half) => Float64Array.from({ length: n }, (_, i) => ((2 * i + 1) / n - 1) * half);

export class Gases {
  t = 0;
  constructor(params, { random = Math.random } = {}) {
    this.luck = Float64Array.from({ length: MOST }, random); // one draw for both kinds and for every temperature, so cooling only ever lets atoms fall
    this.#take(params);
  }
  #take(params) {
    this.params = params;
    if (params.mode === "levels") {
      const n = params.few;
      this.hot = 0.5 * n;
      this.top = Math.max(fermions(above(this.luck.subarray(0, n), Math.exp(-1 / this.hot)))[0], 2 * n) + 1;
      return;
    }
    this.kinds = kindsOf(params);
    if (params.mode === "clouds") {
      const flight = params.flight / 1000;
      const hot = params.hottest * this.kinds[0].gas.EF;
      const wide = this.kinds.map(({ gas, fermion }) => gas.cloud(hot / (fermion ? gas.EF : gas.kTc), flight));
      this.half = [0, 1].map((i) => 2.5 * Math.max(...wide.map((w) => w[i]), ...this.kinds.map(({ gas, fermion }) => (fermion ? gas.edge(flight)[i] / 2.2 : 0))));
      this.curve = null;
      return;
    }
    this.forces = forcesOf(params, this.kinds);
    const { ratio, b, c } = this.forces;
    this.free = trapped({ ratio, b, c: 0 });
    // The force is followed from nothing to its full strength once, and every moment of the run starts from the step before it.
    this.path = [{ share: 0, it: this.free }];
    this.limit = null;
    for (let i = 1; i <= PATH; i++) {
      const it = trapped({ ratio, b, c: (c * i) / PATH, from: this.path.at(-1).it });
      if (it.why) {
        this.limit = { why: it.why, share: it.most / c };
        const last = trapped({ ratio, b, c: 0.9999 * it.most, from: this.path.at(-1).it });
        if (!last.why) this.path.push({ share: this.limit.share, it: last });
        break;
      }
      this.path.push({ share: i / PATH, it });
    }
  }
  set(params) {
    this.#take(params);
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  frame() {
    return { mode: this.params.mode, t: this.t, ...{ levels: () => this.#levels(), clouds: () => this.#clouds(), mixture: () => this.#mixture() }[this.params.mode]() };
  }
  #levels() {
    const n = this.params.few;
    const T = this.hot * (0.1 / this.hot) ** this.t;
    const q = Math.exp(-1 / T);
    const quanta = above(this.luck.subarray(0, n), q);
    return { n, T, top: this.top, bosons: bosons(quanta), fermions: fermions(quanta), mean: means(n, q, this.top + 1), heat: heat(n, q), sea: (n * (n - 1)) / 2, below: quanta.filter((m) => m === 0).length };
  }
  #clouds() {
    const { kinds, params, half } = this;
    const EF = kinds[0].gas.EF;
    const t = params.hottest * (COLDEST / params.hottest) ** this.t;
    const flight = params.flight / 1000;
    const ny = Math.min(Math.max(Math.round((NX * half[1]) / half[0]), 24), 3 * NX);
    const [x, y] = [grid(NX, half[0]), grid(ny, half[1])];
    const seen = kinds.map(({ gas, fermion, n, mass, name }) => {
      const share = (t * EF) / (fermion ? gas.EF : gas.kTc);
      const parts = fermion ? null : gas.column(x, y, { t: share, flight });
      const image = fermion ? gas.column(x, y, { t: share, flight }) : parts.thermal.map((v, i) => v + parts.core[i]);
      const line = new Float64Array(NX);
      for (let i = 0; i < NX; i++) for (let j = 0; j < ny; j++) line[i] += image[i * ny + j];
      // What the same atoms would look like if they were neither: a Gaussian of the width that the temperature gives.
      const wide = (Math.sqrt((t * EF) / mass) / gas.axial) * Math.hypot(1, gas.axial * flight);
      const usual = Float64Array.from(x, (v) => ((n / (Math.sqrt(2 * Math.PI) * wide)) * Math.exp(-((v / wide) ** 2) / 2)) / ((2 * half[1]) / ny));
      return { name, fermion, image, line, usual, share, condensed: fermion ? 0 : gas.fraction(share), energy: energyOf({ gas, fermion }, t * EF) / EF, edge: fermion ? gas.edge(flight) : null };
    });
    this.curve ??= Array.from({ length: 49 }, (_, i) => {
      const at = (i / 48) * Math.max(params.hottest, 0.4);
      return [at, ...kinds.map((k) => energyOf(k, Math.max(at, 1e-9) * EF) / EF)];
    });
    return { kinds: seen, half, ny, warm: t, kelvin: (t * EF) / BOLTZMANN, fermi: EF / BOLTZMANN, critical: kinds[1].fermion ? null : kinds[1].gas.kTc / BOLTZMANN, curve: this.curve };
  }
  #mixture() {
    const { forces, kinds, free, path, limit, t } = this;
    const near = path.findLast(({ share }) => share <= t + 1e-12);
    const gone = limit !== null && t > limit.share;
    const it = gone || Math.abs(near.share - t) < 1e-12 ? near.it : trapped({ ratio: forces.ratio, b: forces.b, c: forces.c * t, from: near.it });
    const now = it.why ? near.it : it; // within a hair of the limit the step from the path can fail, and the state before it is as good
    const most = Math.max(...now.first, ...(kinds[1].fermion ? now.second : [0]));
    // How much of the first kind is where the second is too.
    let [both, all] = [0, 0];
    now.r.forEach((r, i) => {
      const shell = r * r * now.first[i];
      all += shell;
      if (now.second[i] > 1e-6) both += shell;
    });
    return {
      gone: gone ? limit.why : null, now, free, kinds: kinds.map(({ name, fermion }) => ({ name, fermion })), edge: forces.edge, density: forces.density,
      a: this.params.between * t, strength: Math.cbrt(most) * forces.k * metres(Math.abs(this.params.between)) * t, share: both / all, middle: [now.first[0], now.second[0]],
      limit: limit && { ...limit, a: this.params.between * limit.share }, path: path.map(({ share, it: { first, second } }) => [share, first[0] / free.first[0], second[0] / free.second[0]]),
    };
  }
}

// --- words -------------------------------------------------------------------------------------------------------------------------
const long = (m) => (m < 1e-3 ? `${(1e6 * m).toFixed(m < 1e-5 ? 1 : 0)} µm` : `${(1e3 * m).toFixed(1)} mm`);
const cold = (K) => (K >= 1e-6 ? `${(1e6 * K).toFixed(2)} µK` : `${(1e9 * K).toFixed(0)} nK`);
const bohrs = (a) => `${signed(a, Math.abs(a) < 10 ? 1 : 0)} a₀`;
const ofTen = (v) => {
  const n = Math.floor(Math.log10(v));
  return `${(v / 10 ** n).toFixed(1)} × ${power(n)}`;
};
const second = ({ kinds: [one, two] }) => (one.name === two.name ? `${two.name} in the other spin state` : two.name);
const trust = (x) => (x < 0.3 ? "small, as this theory needs" : x < 1 ? "so large that this theory is rough" : "too large for this theory");
const enough = "Fermions of one spin state hardly ever collide when they are cold, so they cannot cool themselves. The other kind does it for them.";

const TOLD = {
  levels({ n, T, below, bosons: [top] }) {
    if (T > 0.3 * n) return `Both traps hold ${n} atoms and are equally warm. Bosons may share a level. Of fermions, each level takes one at most. While it is this warm there are levels enough, and the rule hardly shows.`;
    if (top > 0) return `It gets colder, and the atoms fall. ${below ? `${upper(count(below))} of the bosons ${below === 1 ? "is" : "are"} in the lowest level already.` : "The bosons head for the lowest level."} A fermion can only fall into a level that is empty, and low ones are full.`;
    return "As cold as it gets. The bosons are all in the lowest level. The fermions have filled the levels from the bottom up, one each: this is the Fermi sea, and its surface is the Fermi energy. None of them can fall any further.";
  },
  clouds(frame) {
    const [one, two] = frame.kinds;
    if (two.fermion) return frame.warm > 0.5 ? "Two spin states of one atom. Each is a gas of fermions, and atoms of different spin can meet, which is how they cool each other." : `Both have stopped shrinking. ${upper(one.name)} fills its trap level by level in each spin state, and the lowest places are taken. Whatever they do to each other is left out here: press “Two gases that touch” for that.`;
    if (frame.warm > 0.5) return `${upper(one.name)} is a fermion and ${two.name} a boson. They sit in one trap at one temperature, and as long as it is warm they look the same. ${enough}`;
    if (two.condensed === 0) return `Still no sharp change. Both clouds shrink as they cool, but the ${one.name} is already a little larger than an ordinary gas would be, and the ${two.name} a little smaller.`;
    if (one.share > 0.15) return `The ${two.name} has begun to condense: a sharp peak grows in its middle. Nothing sudden ever happens to the ${one.name}. It shrinks less and less.`;
    return `The ${two.name} is nearly all in one wave. The ${one.name} has stopped shrinking. Its low levels are full, so most atoms have to sit high up, and that holds the cloud open against the trap. The same pressure keeps white dwarf stars from falling in.`;
  },
  mixture(frame, p) {
    const [one, two] = frame.kinds;
    const other = two.name;
    if (frame.gone === "collapse") return `There is no such gas. Each kind pulls the other into its own middle, that makes both denser, and the denser they get the harder they pull. Beyond ${bohrs(frame.limit.a)} nothing in this theory stops them. In experiments such a gas collapses within some ten milliseconds and loses atoms.`;
    if (frame.gone) return "The two push so hard here that this theory would have equal numbers of them part into regions of one spin each. That is where it stops being right, so nothing is drawn: at such strengths atoms also bind into pairs, and experiments do not simply see what it says.";
    if (frame.a === 0) return "Absolute zero, and so far the two do not feel each other. As the run goes on, the force between them is switched on.";
    if (one.name === other) return p.between > 0 ? "The two spin states push each other apart a little, so both clouds grow." : "The two spin states attract each other, so both clouds shrink and get denser. Very much colder still, atoms of opposite spin would pair up and flow without friction, if there are as many of each. That hardly changes the shape of the cloud, and is not in this picture.";
    if (p.between < 0) return `The ${one.name} is drawn into the condensate and gets denser there, and it pulls the ${other} together in turn.`;
    if (frame.middle[0] === 0) return `The ${other} has pushed the ${one.name} out of its middle altogether. What is left is a ball of one inside a shell of the other${frame.now.jumps.length ? ", with a sharp wall between them" : ""}.`;
    return `The ${other} pushes the ${one.name} outwards. The fermions are thinnest where the condensate is densest.`;
  },
};

function rowsOf(frame, p) {
  if (frame.mode === "levels") {
    return [
      ["Temperature", `$${frame.T.toFixed(frame.T < 1 ? 2 : 1)}\\,\\hbar\\omega/k$`],
      ["Bosons in the lowest level", `${frame.below} of ${frame.n}`],
      ["Bosons' energy", `$${frame.bosons.reduce((a, b) => a + b, 0)}\\,\\hbar\\omega$, ${frame.heat.toFixed(1)} on average`],
      ["Fermions' energy", `$${frame.fermions.reduce((a, b) => a + b, 0)}\\,\\hbar\\omega$, ${(frame.heat + frame.sea).toFixed(1)} on average`],
    ];
  }
  const [one, two] = frame.kinds;
  if (frame.mode === "clouds") {
    return [
      ["Temperature", cold(frame.kelvin)],
      [`${upper(one.name)}: fermion`, `Fermi temperature ${cold(frame.fermi)}, now at ${percent(Math.min(one.share, 1)) === "100.0%" ? one.share.toFixed(2) + " times that" : percent(one.share)}`],
      two.fermion ? [`${upper(two.name)}, the other spin`, `now at ${two.share.toFixed(2)} of its Fermi temperature`]
        : [`${upper(two.name)}: boson`, `condenses at ${cold(frame.critical)}, ${percent(two.condensed)} condensed`],
      ["Energy for each atom, over kT", frame.kinds.map((k) => (k.energy / frame.warm).toFixed(2)).join(" and ")],
      ["Width of the picture", long(2 * frame.half[0])],
    ];
  }
  const { first, second: other, error, tuned, own, states, field } = pairOf(p);
  const measured = pairOf(p).between;
  const at = tuned ? fieldFor(tuned, p.between) : null;
  const close = at !== null && Math.abs(at - tuned.at) < 25 * tuned.width; // the formula is for the neighbourhood of one resonance
  return [
    ["Between the two, as published", `${error ? bohrs(measured).replace(" a₀", ` ± ${error.toFixed(error < 10 ? 1 : 0)} a₀`) : bohrs(measured)}, ${field}`],
    ["For", states],
    ...(own ? [[`Between two atoms of ${two.name}`, bohrs(p.own)]] : []),
    ...(close ? [["This scattering length at about", `${at.toFixed(1)} G`]] : []),
    ["Fermi wave number × scattering length", `${frame.strength.toFixed(2)}, ${trust(frame.strength)}`],
    ...(first === other && p.between < 0 && frame.strength > 0 ? [["Pairs would form below", p.fermions === p.partners ? pairing(frame.strength) : "only known here for as many atoms of each spin"]] : []),
    ["Densest", `${ofTen(Math.max(...frame.now.first) * frame.density * 1e-6)} and ${ofTen(Math.max(...frame.now.second) * frame.density * 1e-6)} per cm³`],
  ];
}
/** Gor'kov and Melik-Barkhudarov's temperature for pairs of opposite spin that attract each other weakly, as a share of the local Fermi temperature. */
export const pairAt = (x) => ((2 / Math.E) ** (7 / 3) * Math.exp(0.5772156649015329) * Math.exp(-Math.PI / (2 * x))) / Math.PI;
const pairing = (x) => (x > 0.7 ? "not known from this theory" : pairAt(x) < 1e-3 ? `${power(Math.floor(Math.log10(pairAt(x))))} of the Fermi temperature` : `${percent(pairAt(x))} of the Fermi temperature`);

const NAMES = Object.entries(pairs).map(([id, { first, second: other }]) => [id, first === other ? `${upper(atoms[first].name)}, two spin states` : `${upper(atoms[first].name)} and ${atoms[other].name}`]);
const usualOf = (id) => ({ between: Number(pairs[id].between.toFixed(1)), ...(pairs[id].own ? { own: Number(pairs[id].own.toFixed(1)) } : {}) });
const whole = (p) => p.mode !== "levels";

export default define({
  name: "fermi-sea",
  title: "Fermi sea and Fermi mixtures",
  tab: "Fermi sea",
  line: "Cool fermions beside bosons: one kind piles up, and the other fills a sea.",
  thumb: { from: 0, to: 1, seconds: 7, hold: 1, params: { mode: "levels", few: 8 } },
  shape: "full",
  params: {
    mode: choice("Look at", [["levels", "A few atoms"], ["clouds", "Two clouds"], ["mixture", "Two gases that touch"]], "clouds"),
    few: range("Atoms of each kind", [2, MOST, 1], 10, { whole: true, when: (p) => !whole(p) }),
    pair: choice("The atoms", NAMES, "he3-he4", { when: whole, brings: usualOf }),
    fermions: range("Fermions", [1e3, 1e7, 1e3], 5e5, { whole: true, log: true, text: (v) => count(Number(v.toPrecision(2))), when: whole }),
    partners: range("Bosons, or atoms in the other spin state", [1e3, 1e7, 1e3], 5e5, { whole: true, log: true, text: (v) => count(Number(v.toPrecision(2))), when: whole }),
    between: range("Scattering length between the two kinds", [-1500, 1500, 0.1], usualOf("he3-he4").between, { exact: true, unit: "a₀", text: (v) => bohrs(v), when: (p) => p.mode === "mixture" }),
    flight: range("Time of flight", [0, 20, 0.5], 0, { text: (v) => (v ? `${v.toFixed(1)} ms` : "in the trap"), when: (p) => p.mode === "clouds" }),
    seen: choice("The picture is", [["cut", "a cut through the middle"], ["side", "what a camera sees"]], "cut", { advanced: true, look: true, when: (p) => p.mode === "mixture", note: "A camera sees all atoms in line with it, so a hole in the middle hardly shows." }),
    own: range("Scattering length of two bosons", [1, 500, 0.1], usualOf("he3-he4").own, { advanced: true, text: (v) => bohrs(v), when: (p) => whole(p) && !spins(p), note: "Each pair of atoms brings the published value. Another one needs a resonance of the bosons." }),
    across: range("The fermions' trap frequency across the axis", [20, 2000, 10], 400, { advanced: true, log: true, text: (v) => `${Math.round(v)} Hz`, when: whole, note: "Both kinds feel the same potential, so heavier atoms swing more slowly." }),
    shape: range("Pull along the axis, against across it", [0.1, 3, 0.05], 0.3, { advanced: true, text: (v) => v.toFixed(2), when: whole }),
    hottest: range("Temperature to start from", [0.2, 3, 0.05], 1.2, { advanced: true, text: (v) => `${v.toFixed(2)} × the Fermi temperature`, when: (p) => p.mode === "clouds" }),
  },
  modes: "mode",
  presets: {
    "Ten and ten": { mode: "levels", few: 10 },
    "Helium-3 around a helium-4 condensate": { mode: "mixture", pair: "he3-he4", fermions: 5e5, partners: 5e5 },
    "A shell of lithium": { mode: "mixture", pair: "li6-k41", fermions: 2e5, partners: 2e4, between: 1200 },
    "Too much pull": { mode: "mixture", pair: "k40-rb87", fermions: 2e6, partners: 3e6, across: 1000 },
    "Two spin states": { mode: "mixture", pair: "yb173-yb173", fermions: 1e5, partners: 5e4 },
  },
  again: { label: "Start again with other atoms" },
  clock: { unit: "of the run", end: 1, rest: 2.5, step: 0.05, pace: (p) => (p.mode === "mixture" ? 1 / 7 : 1 / 12) },
  still: 0.86,
  scrub: { label: "How far along", step: 0.002, text: (t) => `${Math.round(100 * t)}%` },
  simulate: (p, more) => new Gases(p, more),
  readings: (f) => (f.mode === "levels" ? { temperature: f.T, bosons: f.bosons.reduce((a, b) => a + b, 0), fermions: f.fermions.reduce((a, b) => a + b, 0), lowest: f.below }
    : f.mode === "clouds" ? { temperature: f.warm, kelvin: f.kelvin, condensed: f.kinds[1].condensed, first: f.kinds[0].energy, second: f.kinds[1].energy }
      : { length: f.a, strength: f.strength, first: f.middle[0] * f.density, second: f.middle[1] * f.density, shared: f.share, exists: f.gone ? 0 : 1 }),
  pictures: {
    stage: canvas(draw, {
      label: "Atoms in a trap, fermions in one colour and bosons in another. Either a few of them as dots on the trap's levels, or two whole clouds one above the other with their profiles, or two gases in one trap with the density of each along the axis.",
    }),
    chart: canvas(chart, { label: "For a few atoms, how full each level is on average. For two clouds, the energy of an atom against temperature. For two gases that touch, the density of each in the middle against the scattering length between them." }),
  },
  words: [STORY, "Two colours tell the two kinds of atom apart here. They are not phases, as they are in other labs."],
  tell: (frame, p) => ({
    story: TOLD[frame.mode](frame, p),
    figure: frame.mode === "levels" ? [`$${frame.sea}\\,\\hbar\\omega$`, "more in the fermions than in the bosons, at every temperature"]
      : frame.mode === "clouds" ? [frame.kinds[0].energy.toFixed(2), "of the Fermi energy in each fermion. It never falls below 0.75"]
        : frame.gone ? ["–", "no gas at rest exists with this force"] : [percent(frame.share), `of the ${frame.kinds[0].name} is where the ${second(frame)} is`],
    key: frame.mode === "levels" ? "How full each level is on average, worked out exactly for this many atoms."
      : frame.mode === "clouds" ? "Energy of an atom over the Fermi energy, against temperature. Dashed: an ordinary gas."
        : "Density in the middle, against what it is without the force between the two, as that force grows.",
    rows: rowsOf(frame, p),
  }),
  notes: [
    ["Two kinds of particle", "Swap two bosons and their wave stays as it is. Swap two fermions and it changes sign, so two of them can never be in the same state. An atom is a fermion if its protons, neutrons and electrons add up to an odd number. That is why two isotopes of one element can differ so much: helium-3 is a fermion and helium-4 a boson. Strontium and ytterbium have isotopes of both kinds."],
    ["A few atoms", "The trap is a line with levels $\\hbar\\omega$ apart, and the number of atoms is fixed, as it is in a real trap. Fermions on such levels have the same excitations as bosons, one for one: take away the staircase 0, 1, 2 … that they cannot get below, and what is left is a filling that bosons have, with the same odds. So one draw of luck serves both pictures, and the fermions hold $n(n - 1)/2$ quanta more at every temperature. That is special to a harmonic trap along a line."],
    ["Two clouds", "Both kinds have the same temperature and feel the same potential. The fermions are an ideal gas, which cold fermions of one spin state very nearly are. The bosons are the gas of the lab Bose–Einstein condensation: an ideal thermal cloud, and a condensate held open by its own repulsion. What the two do to each other is left out in this picture. Each image is lit to its own brightest place, and the dashed line is what an ordinary gas of as many atoms would look like."],
    ["Two gases that touch", "This is at absolute zero, where each place is taken as a gas of its own, with the energy of a Fermi sea, the repulsion within the condensate and a mean field between the two (Mølmer, Physical Review Letters 80, 1804, 1998). Both densities follow from the least energy. The theory knows when two gases part or collapse, and the formulas for that are those of Viverit, Pethick and Smith (Physical Review A 61, 053605, 2000)."],
    ["Where it stops being right", "It needs the scattering length to be short against the distance between atoms: the Fermi wave number times the scattering length has to be well below 1. For two spin states the next term is about half that product times the one that is kept. Near a resonance, where the gas is one of the most strongly interacting that there are, it says nothing true, so nothing is drawn there. Pairs of opposite spin, the wave nature of the condensate's edge, a wall between separated gases that costs energy, and any temperature are left out too."],
    ["The atoms", "Masses are measured, and so are the scattering lengths, or they were worked out from measured spectra. Each holds for the spin states and the field that are named beside it. Every pair names its source in the guide. For two spin states of metastable helium-3 no value was found, so that mixture is not offered."],
    ["Who did it first", "A Fermi sea of atoms was first seen in potassium-40 by DeMarco and Jin (Science 285, 1703, 1999), who cooled two spin states together. Truscott and others put lithium-6 beside lithium-7 and saw the fermions stop shrinking (Science 291, 2570, 2001). Metastable helium-3 and helium-4 were cooled together by McNamara and others (Physical Review Letters 97, 080404, 2006)."],
  ],
});

// --- pictures ----------------------------------------------------------------------------------------------------------------------
const colours = (theme) => [theme.apart[0], theme.apart[1]];
const rgb = (hex) => [1, 3, 5].map((i) => parseInt(hex.slice(i, i + 2), 16));

function draw(c, state) {
  ({ levels, clouds, mixture })[state.frame.mode](c, state, { top: (state.head ?? 0) + 8, bottom: state.h - Math.max(state.room ?? 0, 8) - 4 });
}

/** Two traps side by side, their levels as rungs, and an atom as a dot. */
function levels(c, { frame, theme, w }, { top, bottom }) {
  const { n, top: most } = frame;
  const from = top + 24;
  const step = (bottom - 14 - from) / most;
  const wide = w / 2 - 18;
  const r = Math.min(0.42 * step, 9, wide / (2.3 * n));
  [["Bosons", frame.bosons, 1], ["Fermions", frame.fermions, 0]].forEach(([name, held, hue], side) => {
    const middle = w * (side ? 0.75 : 0.25);
    const colour = colours(theme)[hue];
    const y = (level) => bottom - 14 - (level + 0.5) * step;
    const reach = (level) => (wide / 2) * Math.sqrt((level + 0.5) / (most + 0.5)); // where the parabola is as high as the level
    const many = new Map();
    for (const level of held) many.set(level, (many.get(level) ?? 0) + 1);
    polyline(c, Array.from({ length: 61 }, (_, i) => {
      const u = i / 30 - 1;
      return [middle + (u * wide) / 2, bottom - 14 - u * u * (most + 0.5) * step];
    }), theme.rule, 1.5);
    for (let level = 0; level < most; level++) polyline(c, [[middle - reach(level), y(level)], [middle + reach(level), y(level)]], many.has(level) ? theme.soft : theme.line, 1);
    for (const [level, m] of many) for (let i = 0; i < m; i++) disc(c, middle + (i - (m - 1) / 2) * 2.3 * r, y(level), r, colour);
    if (side) {
      // The surface of the sea at absolute zero: half a rung above the last full one.
      const at = (y(n - 1) + y(n)) / 2;
      polyline(c, [[middle - reach(n), at], [middle + reach(n), at]], colour, 1, [4, 4]);
      if (frame.T < 0.3 * n && w > 420) {
        c.fillStyle = theme.ink;
        c.textAlign = "left";
        c.fillText("Fermi energy", middle + 14, at - 6);
      }
    }
    c.fillStyle = theme.ink;
    c.textAlign = "center";
    c.fillText(name, middle, top + 8);
  });
  c.textAlign = "left";
}

/** One cloud lit to its own brightest place, in a colour of its own on the paper. */
function light(c, theme, { image, nx, ny, colour, at, keep, key = null }) {
  const [ink, paper] = [rgb(colour), rgb(theme.paper)];
  const brightest = image.reduce((a, b) => Math.max(a, b), 0) || 1;
  pixels(c, { width: nx, height: ny, at, keep, key, fill: (out) => {
    for (let j = 0, q = 0; j < ny; j++) {
      for (let i = 0; i < nx; i++, q += 4) {
        const s = Math.sqrt(image[i * ny + ny - 1 - j] / brightest);
        for (let k = 0; k < 3; k++) out[q + k] = Math.round(paper[k] + (ink[k] - paper[k]) * s);
        out[q + 3] = 255;
      }
    }
  } });
}
/** A filled curve on the line `base`, `tall` points high at 1. */
function hill(c, points, base, colour, alpha = 0.25) {
  c.save();
  c.globalAlpha = alpha;
  c.beginPath();
  c.moveTo(points[0][0], base);
  for (const [x, y] of points) c.lineTo(x, y);
  c.lineTo(points.at(-1)[0], base);
  c.closePath();
  c.fillStyle = colour;
  c.fill();
  c.restore();
  polyline(c, points, colour, 2);
}

function clouds(c, { frame, theme, w, keep }, { top, bottom }) {
  const { kinds, half: [a, r], ny } = frame;
  const gap = 12;
  const each = (bottom - top - gap) / 2;
  const words = 20;
  const room = each - words;
  const scale = Math.min((w - 16) / (2 * a), (0.6 * room) / (2 * r)); // the same both ways and for both clouds
  const [wide, high] = [2 * a * scale, 2 * r * scale];
  const x0 = (w - wide) / 2;
  kinds.forEach((kind, i) => {
    const y0 = top + i * (each + gap) + words;
    const colour = colours(theme)[kind.fermion ? 0 : 1];
    light(c, theme, { image: kind.image, nx: NX, ny, colour, at: [x0, y0, wide, high], keep: (keep[`cloud${i}`] ??= {}) });
    if (kind.edge) {
      c.beginPath();
      c.ellipse(w / 2, y0 + high / 2, Math.min(kind.edge[0], 1e9) * scale, kind.edge[1] * scale, 0, 0, 2 * Math.PI);
      c.setLineDash([3, 5]);
      c.strokeStyle = theme.soft;
      c.lineWidth = 1;
      c.stroke();
      c.setLineDash([]);
    }
    const base = y0 + room;
    const tall = Math.min(room - high - 10, 150);
    const brightest = kind.line.reduce((m, v) => Math.max(m, v), 0);
    const curve = (line) => Array.from(line, (v, k) => [x0 + ((k + 0.5) / NX) * wide, base - (v / brightest) * tall]);
    polyline(c, [[x0, base], [x0 + wide, base]], theme.rule, 1);
    hill(c, curve(kind.line), base, colour);
    // The ordinary gas gets far narrower and higher than the plot, and leaves it at the top.
    const usual = curve(kind.usual);
    const inside = (points) => points.filter(([, y]) => y > base - 1.12 * tall);
    if (usual.some(([, y]) => y <= base - 1.12 * tall)) for (const side of [usual.slice(0, NX / 2), usual.slice(NX / 2)]) polyline(c, inside(side), theme.soft, 1.5, [5, 5]);
    else polyline(c, usual, theme.soft, 1.5, [5, 5]);
    c.fillStyle = theme.ink;
    c.textAlign = "left";
    const other = i && kinds[0].name === kind.name;
    c.fillText(`${upper(kind.name)}${other ? ", the other spin state" : ""}`, 10, y0 - 6);
    c.textAlign = "right";
    c.fillStyle = theme.soft;
    c.fillText(kind.fermion ? `fermion, at ${kind.share.toFixed(2)} of its Fermi temperature` : kind.condensed ? `boson, ${percent(kind.condensed)} condensed` : `boson, at ${kind.share.toFixed(2)} of where it condenses`, w - 10, y0 - 6);
  });
  c.textAlign = "left";
}

function mixture(c, { frame, params, theme, w, keep }, { top, bottom }) {
  const { now, free, edge: [a, r], gone, kinds, density } = frame;
  const hues = [colours(theme)[0], kinds[1].fermion ? theme.apart[2] : colours(theme)[1]];
  const room = bottom - top;
  const reach = 0.84 * free.r.at(-1); // of the Fermi radius: somewhat beyond the larger of the two
  const scale = Math.min((w - 16) / (2 * a * reach), (0.5 * room) / (2 * r * reach));
  const [wide, high] = [2 * a * reach * scale, 2 * r * reach * scale];
  const [x0, y0] = [(w - wide) / 2, top + 4];
  const shown = gone ? null : now;
  if (shown) {
    // Both colours in one picture: the paper, then as much of each colour as there are atoms.
    const n = 220;
    const look = params.seen === "side" ? [through(shown, shown.first), through(shown, shown.second)] : [between(shown, shown.first), between(shown, shown.second)];
    const table = look.map((f) => Float64Array.from({ length: 512 }, (_, i) => f((i / 511) * reach * Math.SQRT2)));
    const brightest = table.map((v) => v.reduce((m, x) => Math.max(m, x), 0) || 1);
    const [ink, paper] = [hues.map(rgb), rgb(theme.paper)];
    const tall = Math.max(24, Math.min(Math.round((n * high) / wide), 3 * n));
    pixels(c, { width: n, height: tall, at: [x0, y0, wide, high], keep: (keep.both ??= {}), fill: (out) => {
      for (let j = 0, q = 0; j < tall; j++) {
        for (let i = 0; i < n; i++, q += 4) {
          const p = Math.hypot((2 * i + 1) / n - 1, (2 * j + 1) / tall - 1) * reach;
          const x = Math.min((p / (reach * Math.SQRT2)) * 511, 510.999);
          const k = Math.floor(x);
          const s = table.map((v, m) => 0.92 * Math.sqrt((v[k] + (x - k) * (v[k + 1] - v[k])) / brightest[m]));
          for (let m = 0; m < 3; m++) {
            const under = paper[m] + (ink[0][m] - paper[m]) * s[0];
            const over = paper[m] + (ink[1][m] - paper[m]) * s[1];
            // Where both are, the mean of the two colours, each by its share.
            out[q + m] = Math.round(s[0] + s[1] > 0 ? (under * s[0] + over * s[1]) / (s[0] + s[1]) : paper[m]);
          }
          out[q + 3] = 255;
        }
      }
    } });
  }
  // Where each would end by itself.
  [free.first, free.second].forEach((v, i) => {
    const end = (v.findLastIndex((x) => x > 0) + 0.5) * free.r[1];
    c.beginPath();
    c.ellipse(w / 2, y0 + high / 2, end * a * scale, end * r * scale, 0, 0, 2 * Math.PI);
    c.setLineDash([3, 5]);
    c.strokeStyle = hues[i];
    c.lineWidth = 1;
    c.stroke();
    c.setLineDash([]);
  });
  if (gone) {
    c.fillStyle = theme.ink;
    c.textAlign = "center";
    c.fillText(gone === "collapse" ? "Both collapse" : "Beyond this theory", w / 2, y0 + high / 2 + 4);
  }
  // Density along the axis, each on a scale of its own.
  const line = y0 + high + 34;
  const base = bottom - 20;
  const tall = Math.max(base - line, 20);
  const x = (s) => w / 2 + s * a * scale;
  polyline(c, [[x0, base], [x0 + wide, base]], theme.rule, 1);
  [["first", 0], ["second", 1]].forEach(([which, i]) => {
    const highest = Math.max(...free[which], ...(shown ? shown[which] : [0]));
    const curve = (v) => {
      const half = Array.from(v, (y, k) => [free.r[k], y]).filter(([s]) => s <= reach);
      return [...half.slice(1).reverse().map(([s, y]) => [x(-s), base - (y / highest) * tall]), ...half.map(([s, y]) => [x(s), base - (y / highest) * tall])];
    };
    if (shown) hill(c, curve(shown[which]), base, hues[i], 0.2);
    polyline(c, curve(free[which]), hues[i], 1, [4, 5]);
    c.fillStyle = hues[i];
    c.textAlign = i ? "right" : "left";
    const name = i && kinds[0].name === kinds[1].name ? "other spin state" : kinds[i].name;
    const small = w < 480;
    c.fillText(`${upper(name)}${small ? "" : `, up to ${ofTen(highest * density * 1e-6)} per cm³`}`, i ? w - 10 : 10, line - 12);
  });
  c.fillStyle = theme.soft;
  c.textAlign = "center";
  c.fillText(`density along the axis, ${long(2 * a * reach)} across`, w / 2, base + 15);
  c.textAlign = "left";
}

function chart(c, { frame, theme, w, h }) {
  const box = [40, 8, w - 58, h - 44];
  const [x0, y0, wide, high] = box;
  const [cool, warm] = colours(theme);
  if (frame.mode === "levels") {
    const { mean, top, n } = frame;
    const x = (v) => x0 + ((v + 0.5) / (top + 1)) * wide;
    const y = (v) => y0 + high - Math.sqrt(v / n) * high; // a square root, so that one atom still shows beside all of them
    axes(c, theme, box, { bottom: { at: x, ticks: even(0, top, w < 320 ? 4 : 8).map(([v, t]) => [v, t]), name: "level" }, left: { at: y, ticks: [0, 1, 4, 9, 16].filter((v) => v <= n).map((v) => [v, String(v)]), name: "atoms" } });
    polyline(c, [[x0, y(1)], [x0 + wide, y(1)]], theme.line, 1);
    for (const [v, colour] of [[mean.bosons, warm], [mean.fermions, cool]]) polyline(c, Array.from(v).flatMap((m, i) => [[x(i - 0.5), y(m)], [x(i + 0.5), y(m)]]), colour, 2);
    return;
  }
  if (frame.mode === "clouds") {
    const { curve, warm: t, kinds } = frame;
    const [end, most] = [curve.at(-1)[0], Math.max(...curve.map((v) => Math.max(v[1], v[2])))];
    const x = (v) => x0 + (v / end) * wide;
    const y = (v) => y0 + high - (v / most) * high;
    axes(c, theme, box, { bottom: { at: x, ticks: even(0, end), name: "temperature over the Fermi temperature" }, left: { at: y, ticks: even(0, most, 4), name: "energy / Fermi energy" } });
    c.save();
    c.beginPath();
    c.rect(...box);
    c.clip();
    polyline(c, [[x(0), y(0)], [x(end), y(3 * end)]], theme.soft, 1.5, [5, 5]);
    kinds.forEach((kind, i) => polyline(c, curve.map((v) => [x(v[0]), y(v[i + 1])]), kind.fermion ? cool : warm, 2));
    kinds.forEach((kind) => disc(c, x(t), y(kind.energy), 5, kind.fermion ? cool : warm));
    c.restore();
    return;
  }
  const { path, t, limit, middle, free, kinds, gone } = frame;
  const most = Math.max(1.2, ...path.map((v) => Math.max(v[1], v[2])));
  const x = (v) => x0 + v * wide;
  const y = (v) => y0 + high - (v / most) * high;
  const full = t > 1e-9 ? frame.a / t : 0;
  axes(c, theme, box, { bottom: { at: x, ticks: full ? even(0, Math.abs(full), 4).map(([v]) => [v / Math.abs(full), signed(Math.sign(full) * v, 0)]) : [[0, "0"]], name: "scattering length, a₀" }, left: { at: y, ticks: even(0, most, 4), name: "density" } });
  if (limit) {
    c.fillStyle = theme.veil(0.12);
    c.fillRect(x(limit.share), y0, wide * (1 - limit.share), high);
  }
  const hues = [cool, kinds[1].fermion ? theme.apart[2] : warm];
  polyline(c, [[x0, y(1)], [x0 + wide, y(1)]], theme.line, 1);
  [1, 2].forEach((i) => polyline(c, path.map((v) => [x(v[0]), y(v[i])]), hues[i - 1], 2));
  if (!gone) [free.first[0], free.second[0]].forEach((v, i) => disc(c, x(t), y(middle[i] / v), 5, hues[i]));
}
