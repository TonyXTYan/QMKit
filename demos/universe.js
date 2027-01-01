// Build your own universe: choose its forces and its particles, and see at once whether it holds together. For every condition that a quantum theory of forces has to
// meet there is a pair of scales. js/gauge.js works them out, demos/parts/universe.js has the presets and the words, demos/parts/universe-view.js the pictures and the
// hand, demos/parts/universe-dark.js the ideas for dark matter and gravity, universe-groups.js the chart of all symmetry groups, clumping.js how matter clumps, galaxy.js, galaxy-run.js and galaxy-view.js how a galaxy turns,
// demos/parts/universe-tools.js the controls that only the site has, and docs/universe.md what it all means.

import { STORY, choice, define, range } from "./kit/define.js";
import { canvas } from "./kit/pictures.js";
import { Fraction, representation } from "../js/gauge.js";
import {
  UNIVERSES, WEIGHS, abelianOf, add, addForce, change, changeForce, families, fate, forceOf, judge, listed, mirrored, opened, readRep, remove, removeForce, scaleOf, simpleOf, strength, tray, universe, verdict,
} from "./parts/universe.js";
import { chart, draw, hand } from "./parts/universe-view.js";
import { SCHEMES } from "./parts/universe-colours.js";
import { DARK, GRAVITY, LARGE, massText, withDark, withoutDark } from "./parts/universe-dark.js";
import { told } from "./parts/universe-groups.js";
import { Clumping, FILM, aged } from "./parts/clumping.js";
import { USUAL } from "./parts/galaxy.js";
import { GALAXIES } from "./parts/galaxy-data.js";
import { Spinning } from "./parts/galaxy-run.js";
import { far, figures, gist, rounded, scientific } from "./parts/galaxy-view.js";
import { bench } from "./parts/universe-tools.js";

const { abs, cos, exp, floor, max, min, sign, sin, sqrt } = Math;
const TIP = 0.3; // radians, the most that a beam tips
const [RATE, SWING] = [2.6, 7]; // how fast a beam comes to rest, and how fast it swings meanwhile, a second
const CALM = 3; // seconds after which everything is at rest

/** The least common multiple of the denominators of all charges, and of 6: the steps that a hand moves charges by. */
function grainOf(u) {
  let l = 1n;
  const gcd = (a, b) => (b ? gcd(b, a % b) : a);
  for (const spec of [...Object.values(u.fermions), ...Object.values(u.scalars)]) for (const name of abelianOf(u)) { const { d } = Fraction.of(spec[name] ?? 0); l = (l * d) / gcd(l, d); }
  return l === 1n || 6n % l === 0n ? 6 : Number(l) > 60 ? 60 : Number(l);
}
const rest = ({ ok, value, left, right, kind }) => (ok ? 0 : kind === "global" ? 0.6 * TIP : sign(value) * TIP * (0.35 + 0.65 * sqrt(abs(value) / (left + right))));

export class Universe {
  t = 0;
  touched = false;
  picked = null;
  weighed = null;
  refused = null;
  past = [];
  beams = new Map(); // of each pair of scales: where its beam was, how fast it moved, when, and where it goes
  born = new Map(); // when each particle came
  glide = new Map(); // where a particle was before its charge changed, and when
  group = null; // the symmetry group that is looked at
  clumps = null;
  spinning = null;
  #known = null;
  #random;
  #luck = 0; // how many random numbers this start has used
  #calm = 0; // when all but the film is at rest
  get end() { return this.params.show === "galaxy" ? Infinity : max(this.#calm, this.params.show === "clumping" ? this.t + FILM - this.reel : 0); }
  constructor(params, { random = () => 0.5 } = {}) {
    this.params = params;
    const drawn = []; // a start once more has the same luck, as its seed says
    this.#random = () => (this.#luck < drawn.length ? drawn[this.#luck++] : drawn[this.#luck++] = random());
    this.#start();
  }
  #start() {
    this.#luck = 0;
    this.full = this.#made();
    this.axis = abelianOf(this.full)[0] ?? null;
    this.grain = grainOf(this.full);
    this.now = { ...this.full, fermions: {}, scalars: {} };
    this.#show();
    this.#film();
    this.#spin();
  }
  #made() {
    const { universe: it, missing } = withDark(universe(this.params.universe, this.params.families), this.params.dark);
    this.missing = missing;
    return it;
  }
  /** Starts the film of clumping matter where that is what shows. */
  #film() {
    if (this.params.show !== "clumping" || this.clumps) return;
    this.clumps = new Clumping(this.#random);
    this.reel = 0; // seconds of it that have been shown
  }
  /** Lets a galaxy turn where that is what shows. */
  #spin() {
    if (this.params.show !== "galaxy") return;
    if (this.spinning) this.spinning.set(galaxyOf(this.params));
    else this.spinning = new Spinning(galaxyOf(this.params), this.#random);
  }
  /** Lines the marked stars of the galaxy up again. */
  line() {
    this.spinning?.line();
  }
  /** The film once more, from other ripples. */
  sky() {
    this.clumps = null;
    this.#film();
  }
  /** Looks at a symmetry group, by its name in the chart, or at none. */
  look(name) {
    this.group = name;
    this.refused = null;
  }
  /** What comes by itself, until a hand does something: the particles one after the other, and then one of them has its charge changed and put back. */
  #show() {
    const { full } = this;
    const ids = [...Object.keys(full.fermions).map((id) => ["fermions", id]), ...Object.keys(full.scalars).map((id) => ["scalars", id])];
    const gap = min(0.75, 4.4 / max(ids.length, 1));
    const comes = ([kind, id]) => { if (!this.now[kind][id]) { this.now = { ...this.now, [kind]: { ...this.now[kind], [id]: full[kind][id] } }; this.born.set(id, this.t); } };
    const pair = ([kind, id]) => ids.filter(([k, o]) => k === kind && full[kind][id].mass && full[k][o].mass === full[kind][id].mass); // two that share a mass come together
    this.script = ids.map((it, k) => ({ t: 0.5 + k * gap, do: () => [it, ...pair(it)].forEach(comes) }));
    const all = 0.5 + ids.length * gap + 1.8;
    this.#calm = all;
    const id = Object.keys(full.fermions).filter((it) => !full.fermions[it].mass).at(-1); // a mass of its own holds a charge fast
    if (id && this.axis && judge(full).free) {
      const charge = Fraction.of(full.fermions[id][this.axis] ?? 0);
      const to = (k) => () => { this.#from(id); this.now = change(full, id, { [this.axis]: String(charge.plus(`${k}/${this.grain}`)) }); this.picked = k ? id : null; };
      this.script.push(...[-1, -2, -3].map((k, i) => ({ t: all + 0.3 * i, do: to(k) })), ...[-2, -1, 0].map((k, i) => ({ t: all + 3 + 0.3 * i, do: to(k) })));
      this.#calm = all + 6.2;
    }
    this.#weigh();
  }
  #from(id) {
    const spec = this.now.fermions[id] ?? this.now.scalars[id];
    if (spec && this.axis) this.glide.set(id, { was: this.#seen(id, Number(Fraction.of(spec[this.axis] ?? 0))), at: this.t, axis: this.axis });
  }
  #seen(id, value) {
    const g = this.glide.get(id);
    return g && g.axis === this.axis ? value + (g.was - value) * exp(-14 * (this.t - g.at)) : value;
  }
  get judged() {
    const { top, gravity, dimensions } = this.params;
    const by = `${top} ${gravity} ${dimensions}`;
    if (this.#known?.of !== this.now || this.#known.by !== by) this.#known = { of: this.now, by, is: judge(this.now, { top, gravity, dimensions }) };
    return this.#known.is;
  }
  /** Where a beam is, and how fast it moves: a swing that dies away. */
  #beam({ from, speed, at, to }) {
    const s = this.t - at;
    const a = from - to;
    const b = (speed + RATE * a) / SWING;
    const e = exp(-RATE * s);
    const [c, d] = [cos(SWING * s), sin(SWING * s)];
    return [to + e * (a * c + b * d), e * ((b * SWING - RATE * a) * c - (a * SWING + RATE * b) * d)];
  }
  /** Lets every beam go to where it has to be now. */
  #weigh() {
    const before = this.beams;
    this.beams = new Map(this.judged.conditions.map((q) => {
      const was = before.get(q.id);
      const to = rest(q);
      if (was?.to === to) return [q.id, was];
      const [from, speed] = was ? this.#beam(was) : [0, 0];
      return [q.id, { from, speed, at: this.t, to }];
    }));
  }
  advance(by) {
    const to = this.t + by;
    while (this.script.length && this.script[0].t <= to) {
      const it = this.script.shift();
      this.t = max(this.t, it.t);
      it.do();
      this.#weigh();
    }
    this.t = to;
    if (this.params.show === "clumping") this.clumps.to((this.reel += by) / FILM);
    if (this.params.show === "galaxy") this.spinning.advance(by);
  }
  set(params, changed) {
    if (changed.includes("universe")) {
      if (!this.touched && !this.past.length) return false;
      this.params = params;
      this.afresh();
      return true;
    }
    if (changed.includes("families") || changed.includes("dark")) {
      if (this.touched) {
        const was = this.params;
        const next = withDark(families(withoutDark(this.full), was.families, params.families), params.dark);
        this.missing = next.missing;
        this.#keep("families");
        this.#take(next.universe);
      } else {
        this.params = params;
        this.full = this.#made();
        for (const kind of ["fermions", "scalars"]) this.now = { ...this.now, [kind]: Object.fromEntries(Object.keys(this.now[kind]).map((id) => [id, this.full[kind][id]])) };
        this.script = [];
        this.now = this.full;
        this.picked = null;
        for (const id of [...Object.keys(this.full.fermions), ...Object.keys(this.full.scalars)]) if (!this.born.has(id)) this.born.set(id, this.t);
      }
      this.#calm = max(this.t + CALM, this.touched ? 0 : this.#calm);
    }
    this.params = params;
    this.#weigh();
    this.#film();
    this.#spin();
    return true;
  }

  // --- what a hand can do -------------------------------------------------------------------------------------------------------
  #begin() {
    if (this.touched) return;
    this.touched = true;
    this.script = [];
    if (this.now !== this.full) {
      this.now = this.full;
      this.picked = null;
      for (const id of [...Object.keys(this.full.fermions), ...Object.keys(this.full.scalars)]) if (!this.born.has(id)) this.born.set(id, this.t);
    }
  }
  /** Notes where to go back to. Steps with the same `gesture`, as while a hand pulls, go back at once. */
  #keep(gesture = null) {
    if (gesture === null || this.gesture !== gesture) this.past.push({ universe: this.full, axis: this.axis, grain: this.grain });
    if (this.past.length > 200) this.past.shift();
    this.gesture = gesture;
  }
  /** Does something to the universe. What the engine refuses leaves it as it was, and is told. */
  #do(make, gesture = null) {
    this.#begin();
    let next;
    this.refused = null;
    try {
      next = make(this.full);
      judge(next);
    } catch (e) {
      if (!/^gauge: /u.test(e.message)) throw e;
      this.refused = e.message.replace("gauge: ", "");
      return false;
    }
    this.#keep(gesture);
    this.#take(next);
    return true;
  }
  #take(next) {
    this.now = this.full = next;
    for (const id of [...Object.keys(next.fermions), ...Object.keys(next.scalars)]) if (!this.born.has(id)) this.born.set(id, this.t);
    for (const id of this.born.keys()) if (!next.fermions[id] && !next.scalars[id]) this.born.delete(id);
    if (this.picked && !next.fermions[this.picked] && !next.scalars[this.picked]) this.picked = null;
    if (!abelianOf(next).includes(this.axis)) this.axis = abelianOf(next)[0] ?? null;
    this.#weigh();
    if (this.weighed && !this.beams.has(this.weighed)) this.weighed = null;
    this.#calm = this.t + CALM;
  }
  pick(id) {
    this.#begin();
    this.#weigh();
    this.picked = id;
    this.refused = null;
    if (id) this.weighed = null;
    this.#calm = this.t + CALM;
  }
  weigh(id) {
    this.#begin();
    this.#weigh();
    this.weighed = id;
    this.refused = null;
    if (id) this.picked = null;
    this.#calm = this.t + CALM;
  }
  /** Another charge along the picture's height: the next one, or the one named. */
  turnTo(name = null) {
    this.#begin();
    const all = abelianOf(this.full);
    this.axis = name ?? all[(all.indexOf(this.axis) + 1) % all.length] ?? null;
    this.#weigh();
    this.#calm = this.t + CALM;
  }
  /** Puts in a particle, in as many copies as there are families if it is matter. One that is there already gets that many more. */
  put(spec, scalar, charges = {}) {
    const all = { ...spec, ...Object.fromEntries(Object.entries(charges).filter(([, v]) => v !== "0")) };
    const kind = scalar ? "scalars" : "fermions";
    const copies = scalar || all.weak === "3" ? 1 : this.params.families; // a triplet is no part of a family of ours
    let to;
    const done = this.#do((u) => {
      const alike = Object.entries(u[kind]).find(([, it]) => !it.mass && !it.real && it.hand !== "right" && same(u, it, all));
      if (alike) return change(u, (to = alike[0]), { copies: (alike[1].copies ?? 1) + copies });
      const next = add(u, copies === 1 ? all : { ...all, copies }, { scalar });
      to = next.id;
      return next.universe;
    });
    if (done) [this.picked, this.weighed] = [to, null];
  }
  drop(id) {
    this.#do((u) => remove(u, id));
  }
  /** Another charge for a particle. */
  move(id, name, charge, gesture = null) {
    if (this.#do((u) => change(u, id, { [name]: Fraction.of(charge).zero ? null : charge }), gesture)) this.picked = id;
  }
  /** Anything else about a particle: a representation, how many copies, a mass. */
  alter(id, what) {
    if (this.#do((u) => change(u, id, what))) { this.picked = id; this.grain = max(this.grain, grainOf(this.full)); }
  }
  /** One step more or less of a charge, as a button or a key does it. */
  nudge(id, name, by) {
    const spec = this.full.fermions[id] ?? this.full.scalars[id];
    if (spec) this.move(id, name, String(Fraction.of(spec[name] ?? 0).plus(`${by}/${this.grain}`)));
  }
  more(id, by) {
    const spec = this.full.fermions[id] ?? this.full.scalars[id];
    if (spec) this.alter(id, { copies: max(1, (spec.copies ?? 1) + by) });
  }
  /** The particle that could give this one a mass: everything about it is the other way round. */
  partner(id) {
    this.#do((u) => mirrored(u, id));
  }
  force(what, ...rest) {
    let added = null;
    const done = this.#do((u) => {
      if (what === "remove") return removeForce(u, ...rest);
      if (what === "change") return changeForce(u, ...rest);
      const next = addForce(u, ...rest);
      added = next.name;
      return next.universe;
    });
    if (done && added && abelianOf(this.full).includes(added)) this.axis = added;
  }
  strength(name, inverse, gesture = null) {
    this.#do((u) => strength(u, name, inverse), gesture);
  }
  /** A whole universe, from a file or from the last visit. */
  load(text) {
    this.#do(() => opened(text));
    this.grain = grainOf(this.full);
  }
  /** From the start once more. A universe that was built by hand goes into the undo, with the steps that led to it. */
  afresh() {
    if (this.touched) {
      this.#keep();
      this.past.at(-1).missing = this.missing;
    }
    Object.assign(this, { t: 0, touched: false, picked: null, weighed: null, refused: null, gesture: null, group: null, clumps: null, spinning: null, beams: new Map(), born: new Map(), glide: new Map() });
    this.#calm = 0;
    this.#start();
  }
  undo() {
    const was = this.past.pop();
    this.gesture = null;
    this.refused = null;
    if (!was) return;
    this.#begin();
    Object.assign(this, { axis: was.axis, grain: was.grain, ...("missing" in was && { missing: was.missing }) });
    this.#take(was.universe);
  }
  /** Everything at rest at once, for a picture that stands still. */
  settle() {
    for (const [id, { to }] of this.beams) this.beams.set(id, { from: to, speed: 0, at: this.t, to });
    this.glide.clear();
    for (const id of this.born.keys()) this.born.set(id, -9);
  }

  /** What the tray holds, as the pictures need it. `twin` marks what looks like something else in there. */
  #tray() {
    const all = tray(this.now).map((it) => ({
      ...it, reps: simpleOf(this.now).filter((name) => it.spec[name]).map((name) => { const text = readRep(this.now.group[name], it.spec[name]); return { force: name, dim: representation(this.now.group[name], it.spec[name]).dim, text, barred: /\u0304/u.test(text) }; }),
    }));
    const look = (it) => JSON.stringify([it.scalar, it.reps.map((r) => [r.dim, r.barred])]);
    return all.map((it) => ({ ...it, twin: all.some((o) => o !== it && look(o) === look(it)) }));
  }
  frame() {
    const j = this.judged;
    const { axis } = this;
    return {
      ...j, axis, grain: this.grain, picked: this.picked, weighed: this.weighed, refused: this.refused, touched: this.touched, undone: this.past.length > 0,
      fields: j.fields.map((f) => ({ ...f, age: 4 * (this.t - (this.born.get(f.id) ?? -9)), shown: axis ? { [axis]: this.#seen(f.id, f.charges[axis].value) } : null })),
      tilt: Object.fromEntries([...this.beams].map(([id, beam]) => [id, this.#beam(beam)[0]])),
      tray: this.#tray(), order: [...Object.keys(this.full.fermions), ...Object.keys(this.full.scalars)],
      universe: this.full, coming: this.now !== this.full && this.script.length > 0 && !this.touched,
      missing: this.missing, group: this.group, clumps: this.params.show === "clumping" ? this.clumps.frame() : null,
      galaxy: this.params.show === "galaxy" ? this.spinning.frame() : null,
    };
  }
}
/** Whether two fields are the same in all that forces feel. */
function same(u, a, b) {
  return Object.keys(u.group).every((name) => (abelianOf(u).includes(name) ? Fraction.of(a[name] ?? 0).is(b[name] ?? 0) : String(a[name] ?? "1") === String(b[name] ?? "1")));
}

/** A setting that shows only beside the pictures that it changes most. It holds in all of them. */
const beside = (...views) => ({ when: ({ show }) => views.includes(show) });
/** The settings of the galaxy, as galaxy.js takes them. The bulge's stars are heavier for their light than those of the disc, always by the same factor. */
const galaxyOf = (p) => ({
  galaxy: p.galaxy, dark: p.dark, gravity: p.gravity, stars: p.stars, bulge: (p.stars * USUAL.bulge) / USUAL.stars, halo: p.weight < 8 ? null : 10 ** p.weight, spread: p.spread,
  light: 10 ** p.light, scatter: p.scatter, range: p.range, extra: p.extra, screen: p.screen,
});
const turning = (p) => p.show === "galaxy";
const PLAIN = { universe: "ours", families: 3, dark: "none", gravity: "einstein" };
const capital = (text) => text[0].toUpperCase() + text.slice(1);
/** What a picked particle is, in a sentence. */
function described(f, frame) {
  const feels = [...f.reps.map((r) => `the ${forceOf(r.force).words} as a ${r.text}`), ...Object.entries(f.charges).filter(([, q]) => q.value !== 0).map(([name, q]) => `${forceOf(name).words} with the charge ${q.text}`)];
  const states = f.dim * f.copies;
  return `${f.id}: ${f.known ? `in our universe this is ${f.known}. ` : ""}${f.scalar ? "A scalar, so no scale weighs it. " : ""}${feels.length ? `It feels ${listed(feels)}. ` : "It feels no force at all. "}${f.dim} state${f.dim === 1 ? "" : "s"}${f.copies === 1 ? "" : `, ${f.copies} times over, so ${states}`}.${f.mass ? ` It has a mass of its own, ${massText(f.mass)}.` : ""}${suits(f)}${frame.axis && !f.scalar ? " Pull it up or down for another charge." : ""}`;
}
/** Whether it could be dark matter, in a sentence. For what we know well only where that is news. */
function suits({ dark, known }) {
  if (!dark || known) return dark?.grade === "could" ? ` It could be dark matter: ${dark.why}.` : "";
  return { could: ` It could be dark matter: ${dark.why}.`, hardly: ` It could hardly be dark matter: ${dark.why}.`, no: ` It can't be dark matter: ${dark.why}.` }[dark.grade];
}
/** What the film of clumping matter shows now. */
function film({ a, age, done }) {
  if (done) return "Today. With dark matter there are clumps where galaxies can form. Without it, the same first ripples have hardly grown, and the gas is nearly as even as it was: no galaxies, no stars and nobody to look. That is one reason to think that dark matter is there.";
  if (a < 1 / 1090) return `${capital(aged(age))} after the Big Bang. Light still holds the gas and keeps it from falling together. Dark matter doesn't feel light, so its faint ripples can grow already.`;
  if (a < 0.1) return `${capital(aged(age))} after the Big Bang. Atoms have formed and light has let go of the gas. With dark matter it falls into the hollows that are there already. Without, it has to start from almost nothing.`;
  return `${capital(aged(age))} after the Big Bang. Where there is more matter it pulls more in, and the clumps close in on themselves.`;
}
/** What gravity does among the other forces, in a sentence or two. */
function pulls({ gravity }) {
  if (gravity.which === "none") return " There is no gravity.";
  if (gravity.why) return ` ${gravity.why}.`;
  const near = gravity.level === null ? " Gravity grows with the energy" : ` Gravity is as strong as the others from about ${scaleOf(gravity.level)}`;
  return gravity.which === "extra" ? `${near}, because it has room in ${gravity.n} more dimensions.` : `${near}, and at everyday energies far too weak for this chart.`;
}

export default define({
  name: "universe",
  title: "Build your own universe",
  tab: "Your own universe",
  kind: "games",
  line: "Pick forces and particles, and see at once whether such a universe can exist.",
  shape: "full",
  modes: "show",
  compact: true,
  backends: ["js", "rust"],
  thumb: { from: 0, to: 12.5, seconds: 9, width: 640 },
  params: {
    show: choice("Large picture", [["balance", "Balance"], ["forces", "Forces"], ["lagrangian", "Lagrangian"], ["groups", "Symmetries"], ["clumping", "Clumping"], ["galaxy", "Galaxy"]], "balance"),
    colours: choice("Colours", SCHEMES, "plain", { look: true, ...beside("balance", "forces", "lagrangian", "groups", "galaxy") }),
    universe: choice("Start from", Object.entries(UNIVERSES).map(([id, { words }]) => [id, words]), PLAIN.universe, beside("balance", "forces", "lagrangian", "groups")),
    dark: choice("Dark matter", Object.entries(DARK).map(([id, { words }]) => [id, words]), PLAIN.dark, beside("balance", "lagrangian", "galaxy")),
    gravity: choice("Gravity", Object.entries(GRAVITY).map(([id, { words }]) => [id, words]), PLAIN.gravity, beside("forces", "lagrangian", "galaxy")),
    galaxy: choice("Galaxy", Object.entries(GALAXIES).map(([id, { words }]) => [id, words]), USUAL.galaxy, beside("galaxy")),
    families: range("Families of matter", [1, 9, 1], PLAIN.families, { whole: true, ...beside("balance", "forces"), note: "Copies of each kind of matter. Nobody knows why ours has three." }),
    stars: range("Weight of the stars", [0.1, 1, 0.05], USUAL.stars, { advanced: true, when: turning, text: (v) => `${v} suns for the light of one`, note: "In infrared light. 0.5 is what the colours of stars tell, and nobody knows it better than to a quarter or so." }),
    weight: range("Mass of the halo", [7.95, 13, 0.05], 7.95, { advanced: true, when: (p) => turning(p) && p.dark !== "none", text: (v) => (v < 8 ? "what fits best" : `${scientific(10 ** v)} suns`), note: "At the left end the lab takes the one that comes closest to the measured speeds." }),
    spread: range("How dense its middle is", [-0.3, 0.3, 0.01], USUAL.spread, { advanced: true, when: (p) => turning(p) && p.dark !== "none", text: (v) => `${(10 ** v).toFixed(2)}×`, note: "How much smaller its core is than usual for a halo of this mass. Simulations scatter by about 1.3 times either way." }),
    light: range("Mass of the axion", [-22.5, -3, 0.1], -5.2, { advanced: true, when: (p) => turning(p) && p.dark === "axion", text: (v) => `${scientific(10 ** v)} eV`, note: "About $6 \\times 10^{-6}$ eV also explains a riddle of the strong force. Below $10^{-20}$ eV its waves get as long as the middle of a galaxy." }),
    scatter: range("How much it scatters", [0.1, 10, 0.1], USUAL.scatter, { advanced: true, log: true, when: (p) => turning(p) && p.dark === "hidden", text: (v) => `${v} cm²/g`, note: "The area that a gram of it has for its own kind. Clusters of galaxies allow 0.13." }),
    range: range("Gravity reaches about", [10, 5000, 10], USUAL.range, { advanced: true, log: true, when: (p) => turning(p) && p.gravity === "massive", text: far, note: "The heavier a graviton, the shorter: $\\hbar/mc$." }),
    extra: range("The scalar's pull, against gravity", [0, 1, 0.01], 0.33, { advanced: true, when: (p) => turning(p) && p.gravity === "scalar", text: (v) => `${Math.round(100 * v)}%`, note: "One third is what theories have that change the curvature in Einstein's equation, $f(R)$." }),
    screen: range("It hides inside", [0, 40, 0.5], USUAL.screen, { advanced: true, when: (p) => turning(p) && p.gravity === "scalar", text: (v) => `${v} kpc`, note: "In dense places such a field can hide. It must do so near the sun." }),
    top: range("The chart goes up to", [4, 45, 1], 19, { advanced: true, whole: true, text: (v) => `10^${v} GeV`, note: "At about $10^{19}$ GeV gravity is as strong as can be, and nobody knows what holds beyond. The chart always reaches past the energy where the forces start." }),
    dimensions: range("Extra dimensions", [2, 6, 1], 2, { advanced: true, whole: true, when: (p) => p.gravity === "extra" && !turning(p), note: `They are small circles that only gravity feels. The line is drawn for the lowest scale that the LHC leaves, ${Object.entries(LARGE).map(([n, v]) => `${v / 1000} TeV for ${n}`).join(", ")}.` }),
    charges: choice("Strength of a U(1)", [["unified", "As in one bigger force"], ["written", "As the charges are written"]], "unified", {
      look: true, advanced: true, note: "All charges could be twice as large with half the coupling. Inside a bigger force their size is fixed, and for hypercharge that makes $1/\\alpha$ three fifths as large. It counts only where the matter could be part of such a force.",
    }),
  },
  presets: {
    "Our universe": { ...PLAIN, show: "balance" },
    "Find the dark matter": { ...PLAIN, universe: "unseen", show: "balance" },
    "Do our forces meet?": { ...PLAIN, show: "forces" },
    "Four colours, two families": { ...PLAIN, universe: "four", families: 2, show: "balance" },
    "So much matter that the strong force is weak": { ...PLAIN, families: 9, show: "forces" },
    "Gravity with extra dimensions": { ...PLAIN, gravity: "extra", show: "forces", top: 8 },
    "Matter clumps, with dark matter and without": { ...PLAIN, show: "clumping" },
    "A galaxy turns too fast": { ...PLAIN, show: "galaxy" },
    "A galaxy in its dark halo": { ...PLAIN, dark: "triplet", show: "galaxy" },
    "A galaxy with MOND": { ...PLAIN, gravity: "mond", show: "galaxy" },
    "All symmetry groups": { ...PLAIN, show: "groups" },
    "The equation of our universe": { ...PLAIN, show: "lagrangian" },
    "The equation of one force": { ...PLAIN, universe: "georgi", show: "lagrangian" },
  },
  clock: { unit: "s", pace: () => 1, step: 0.25, rest: null, hold: false },
  still: (p) => (p.show === "clumping" ? FILM : p.show === "galaxy" ? 4 : 5.9 + (p.universe === "empty" ? -4 : 0)),
  simulate: (params, { random }) => new Universe(params, { random }),
  readings: ({ free, conditions, forces, states }) => ({
    possible: free ? 1 : 0, scales: conditions.length, tipped: conditions.filter((c) => !c.ok).length, states, ...Object.fromEntries(forces.map((f) => [`b_${f.name}`, f.slope])),
  }),
  again: { act: "afresh" },
  buttons: [
    { label: "Undo", act: "undo", off: ({ undone }) => !undone, when: ({ show }) => show !== "clumping" && show !== "galaxy" },
    { label: "Line the stars up again", act: "line", when: turning },
    { label: "Another sky", act: "sky", when: ({ show }) => show === "clumping" },
  ],

  pictures: {
    stage: canvas(draw, {
      hand,
      hint: null,
      label: "Six pictures. In the first, particles stand at the height of their charge, drawn as one dot for each state, with a tray of new ones under them and a pair of scales for each condition beside them. In the second, the strength of each force is a line against energy, with a point to pull at. The third is the Lagrangian, a line for each force and each particle, and for gravity. The fourth is a chart of all symmetry groups that a force can have. The fifth shows matter as it clumps while the universe grows, in three squares: dark matter, gas with dark matter, and gas without. The sixth is a galaxy from above, as it was measured and as the chosen gravity and dark matter have it, over a chart of the speeds. In the first, arrow keys go from particle to particle and change the charge, plus and minus the number of copies, and Delete takes one out.",
    }),
    chart: canvas(chart, { label: "The strength of each force and of gravity against energy, as 1 over α" }),
  },

  words: [
    "Pull a particle up or down to change its charge. Drag new ones in from the tray, and drag one onto the tray to take it out. When every pair of scales is level, the forces and the matter go together.",
    STORY,
    "Forces and matter don't go together as they please. For each force the quantum theory has conditions that all kinds of matter must meet between them, or its chances no longer add up to 100%. Our own list looks odd, with charges such as 1/6 and −2/3, and it meets every one of them.",
    "What you build here is a quantum field theory, the kind that physicists write down: a list of symmetries and of fields. “Lagrangian” shows it in their language.",
  ],
  tell: (f, p) => {
    const says = verdict(f);
    const tipped = f.conditions.filter((c) => !c.ok);
    const field = f.fields.find((it) => it.id === f.picked);
    const scale = f.conditions.find((c) => c.id === f.weighed);
    const could = f.fields.filter((it) => it.copies && it.dark?.grade === "could").map((it) => it.id);
    const story = () => {
      if (f.refused) return `That doesn't work: ${f.refused}.`;
      if (f.clumps) return film(f.clumps);
      if (f.galaxy) return gist(f.galaxy);
      if (p.show === "groups") return f.group ? told(f.group) : "Every force rests on a symmetry, and these are all that there can be: four families that go on for ever, five that belong to none, and U(1). Tap one to see what it is, and add it to your universe.";
      if (f.coming) return "Particle by particle, a universe comes together. Each one tips some scales, and only all of them together leave every scale level.";
      if (f.missing) return `That kind of dark matter can't be here: ${f.missing}.`;
      if (field && f.touched) return `${says.short}. ${tipped.length ? `${says.why} ` : ""}${described(field, f)}`;
      if (scale) return `${WEIGHS[scale.kind](scale.factors)} ${scale.shares.length ? `Here: ${listed(scale.shares.map((s) => `${s.field} ${s.text}`))}. ` : "Nothing here feels it. "}${scale.kind === "global" ? `${scale.sum}, which is ${scale.ok ? "even" : "odd"}.` : `Together ${scale.sum}.`}`;
      if (p.show === "forces") return `Each force changes with energy, because empty space is full of the particles you chose. ${f.forces.length > 1 ? "Pull at a point to make a force stronger or weaker." : ""}${f.meet.length ? " Where two lines cross, two forces are equally strong." : ""}${f.mixed ? " The charges of this matter join two U(1)s, so both lines end at the cross, together and before they reach 0." : ""}${pulls(f)}`;
      if (p.show === "lagrangian") return `One line for each force and one for each particle. All that is above follows from it. Tap a line to pick its particle.${p.gravity === "einstein" ? "" : ` ${GRAVITY[p.gravity].about} ${GRAVITY[p.gravity].stand}`}`;
      if (p.gravity !== "einstein" && p.dark === "none") return `${says.short}. ${GRAVITY[p.gravity].about} ${GRAVITY[p.gravity].stand}`;
      if (p.dark !== "none") return `${says.short}. ${DARK[p.dark].about} ${DARK[p.dark].stand}`;
      if (p.universe === "unseen") return `${says.short}. ${could.length ? `${listed(could)} could be the dark matter. Whether ${could.length > 1 ? "they are" : "it is"}, only experiments can tell.` : UNIVERSES.unseen.about}`;
      return `${says.short}. ${says.why}${f.touched ? "" : ` ${UNIVERSES[p.universe].about}`}`;
    };
    if (f.clumps) {
      const { a, age, rough } = f.clumps;
      return {
        story: story(), figure: [aged(age), "since the Big Bang"], bar: { value: Math.min(1, age / 13.8), mark: null },
        key: "$1/\\alpha$ of each force against energy: this belongs to the other pictures.",
        rows: [["Size of the universe", a > 0.995 ? "as today" : `${1 / a > 10 ? Math.round(1 / a).toLocaleString("en-AU") : (1 / a).toFixed(1)} times smaller than today`],
          ...[["dark", "Dark matter"], ["gas", "Gas with dark matter"], ["bare", "Gas without it"]].map(([key, words]) => [`${words}, lumpiness`, rough[key] ? String(Number(rough[key].toPrecision(2))) : "0"])],
      };
    }
    if (f.galaxy) {
      const { gone, off, points } = f.galaxy;
      const fit = Number.isFinite(off);
      return {
        story: story(), figure: gone ? ["None", "of the stars stays"] : !fit ? ["Unavailable", "no valid circular-speed fit"] : [`${rounded(off)} km/s`, "off the measured speeds, on average"], bar: { value: gone || !fit ? 0 : max(0, 1 - off / max(...points.map(([, v]) => v))), mark: null },
        key: "$1/\\alpha$ of each force against energy: this belongs to the other pictures.", rows: figures(f.galaxy),
      };
    }
    return {
      story: story(),
      figure: [f.conditions.length ? `${f.conditions.length - tipped.length} of ${f.conditions.length}` : "None", f.conditions.length ? `scale${f.conditions.length === 1 ? "" : "s"} level` : "scales, so none can tip"],
      bar: { value: f.conditions.length ? 1 - tipped.length / f.conditions.length : 1, mark: null },
      key: `$1/\\alpha$ of each force against energy, from 10^${floor(f.at - 4 < 0 ? max(f.at - 4, -2) : f.at - 4)} to 10^${f.top} GeV. The lower a line, the stronger the force.`,
      rows: [
        ["States of matter", String(f.states)],
        ["Could be dark matter", could.length ? listed(could) : "nothing here"],
        ...f.forces.map((it) => [`${capital(it.short)}, ${it.kind}`, `$b = ${it.b}$, ${it.later ? `and ${it.later.b} above ${it.later.from}, ` : ""}${fate(it)}`]),
        ["Gravity", f.gravity.end !== null ? `as strong as can be at ${scaleOf(f.gravity.end)}` : f.gravity.which === "none" ? "none" : "no line in the chart"],
      ],
    };
  },
  notes: [
    ["What the scales weigh", "A force acts on a quantum field through its bosons. Draw a triangle of matter with a boson at each corner: if the sum over all kinds of matter is not 0, the symmetry that the force rests on is broken by quantum physics, and chances no longer add up to 100%. This is called an anomaly. Each pair of scales is one such sum, with what counts as plus on one side and as minus on the other. The scales with gravity have two gravitons at the corners."],
    ["Dark matter", "More than four fifths of all matter in our universe is dark: it pulls, and no light comes from it. Nobody knows what it is. A moon marks what could be it by the list alone: it has a state without electric charge and doesn't feel the strong force. “Dark matter” puts in one of six ideas and says how it stands with experiments. Whether a particle lasts long enough, and whether there would be the right amount of it, isn't worked out here."],
    ["Gravity among the forces", "Gravity pulls at energy itself, so it grows with the square of the energy, while the other forces hardly change. That is why its line falls like a cliff near $10^{19}$ GeV. Gravitons carry it, as photons carry light, and at low energies that is a sound quantum theory. Beyond the cliff nobody knows. “Gravity” has other ideas. MOND, which does without dark matter, has no quantum theory, so it has no line."],
    ["All the symmetries", "Wilhelm Killing and Élie Cartan found around 1890 that there are no others. The little pictures are Dynkin diagrams, a complete description of each group. SU(3) is our strong force and SU(2) our weak one. The families go on for ever, and the chart stops at eight charges. Some small groups are the same as others, and say so."],
    ["How matter clumps", "A flat piece of space 330 million light years wide, which grows with the universe, with 16 384 points for each kind of matter. Each pulls at all others. The first ripples are those that the afterglow of the Big Bang shows, the same in both universes. Real gas also has pressure, cools and makes stars, and that isn't in here. The two squares of gas are compared when their universes have the same size."],
    ["How a galaxy turns", "Five galaxies as they were measured, from the SPARC catalogue (Lelli, McGaugh and Schombert, 2016). On the left the stars go round as fast as the gas there does. On the right are the same stars, as fast as the gravity and the dark matter that you choose would have them, and rings show where the marked ones really are. From the light the lab knows how much the stars and the gas weigh. Dots are drawn where the light is, with fainter ones for gas, and shade is dark matter, which nobody can see."],
    ["What the galaxy can't tell", "The mass of a dark halo is fitted to the speeds, and its shape comes from simulations, so a good fit shows that a halo could be there and not that it is. All heavy and slow kinds of dark matter give the same curve. With MOND nothing is fitted. An error in the distance or the tilt of a galaxy moves the whole curve, and isn't in the bars. A disc is weighed as it is with Einstein's gravity, and as if it were a ball in the other theories. In the massive-graviton model an outward net pull means no inward circular orbit in that shell approximation. The plot and the theoretical disc omit those points, and the fit is unavailable if a measured radius has no predicted circular speed."],
    ["Doublets in pairs", "The one marked “pairs” is of another kind. A universe whose weak force acts on an odd number of doublets has no meaning at all, though every triangle is fine. Edward Witten found it in 1982. Four colours show it: they need an even number of families."],
    ["Dots and rings", "A particle has one dot for each of its states. Three side by side are the three colours of a quark, and two below each other the two partners that the weak force turns into one another. Rings are a mirror-image representation, such as the anticolours of an antiquark. Squares in a dashed frame are scalars, such as the Higgs field, which no scale weighs."],
    ["The colours", "A scheme colours each state by what it is, each force, or each state by the size of its electric charge. They are the hues of the Standard Model lab, and no phases. One particle can hold several kinds: ℓ is a neutrino above an electron, and in SU(5) three antiquarks, an electron and a neutrino are one. By force, a particle has a mark on its edge for each force that it feels. The electric charge is $T_3 + Y$, if forces break as ours do. What a scheme can't tell stays grey, like a lepton that you have pulled to a charge that none of ours has. In the galaxy, stars and gas have one colour and dark matter another: the quarks stand for the protons and neutrons that stars consist of, and stars shine because they have charges inside."],
    ["Everything left-handed", "All matter is written as left-handed fields. A right-handed electron appears as its antiparticle, eᶜ, which is left-handed and has the opposite charge. This is only a way of writing, but it makes one list of everything."],
    ["Why these charges?", "Take away the leptons and try to level the scales again. With the quarks fixed there is hardly any choice: one pair with the charge −1/2 and one lone particle with +1. That is why an atom of hydrogen is neutral. The quarks know nothing of the electron, but the scales tie the two together."],
    ["The three lines", "The strength of a force depends on the energy at which you look. Matter screens a charge, and bosons that feel their own force do the opposite. To first order $1/\\alpha$ is a straight line against the logarithm of energy, and $b$ in the figures is its slope, times $2\\pi$ and turned over. In our universe the three lines come close to each other and miss."],
    ["What is made up", "The strengths of our three forces are measured, at the mass of the Z boson. Those of a new force are a guess, and so are the starting points of the theories at high energies, which are what our own forces would have there. Pull at them."],
    ["Physics or story", "“Can't exist” means: not as a quantum theory with just these fields and forces. A very heavy particle that is missing from the list could still save it, and people who find such a list look for one. “Holds together” means that every scale shown here is level, not that a full theory has been proved to exist. Whether such a universe has atoms, stars or anybody in it is not worked out here."],
    ["What is left out", "Most masses, and what matter and scalars do to each other. The Lagrangian names those terms and doesn't list them. Forces that break, as our weak force does at 246 GeV, run on here as if they didn't. Lines are to first order (one loop), so where they cross is good to a factor of ten or so. Where a line nears 0 the force is strong, and nothing here holds any more."],
  ],
  tools: bench,
});
