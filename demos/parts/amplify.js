// A laser amplifier photon by photon: pulses of light that run through pumped atoms, once or a few times, and what the numbers that come out should be. Nothing here draws.
//
// A pulse is light in one mode, so each of its photons meets every atom with the same small chance Q, wherever it is drawn. An atom that is lifted falls as the pulse passes with the chance
// 1 − (1 − Q)^(n + 1), and adds a photon. The n is stimulated emission. The 1 is what the atom does by itself into the same mode, and it is where the noise of an amplifier comes from.
// docs/laser-amplifier.md derives the rest.

const { abs, cos, exp, expm1, floor, log, log1p, max, min, PI, sin } = Math;

export const FIELD = Object.freeze({
  atoms: 144, rows: 6,
  chance: 0.035, // Q
  from: 0.11, to: 0.89, // where the atoms stand, in widths of the picture
  back: 0.045, front: 0.955, // the mirrors that fold the way
  speed: 0.5, // of light, in widths a second
  lives: 1.2, // s, before a lifted atom falls by itself
  most: 40, // photons in a pulse that is sent
});
const { atoms: N, rows, chance: Q, from, to, back, front, speed, lives, most } = FIELD;
/** The most photons that a pulse can have in the end. */
export const TOP = 2 * most + N;
/** The chance that a lifted atom has given a photon when `m` have passed. If atoms below are greedy, it may take one back, and in the end is up or down by even chances. */
const met = (m, greedy) => (greedy ? (1 - (1 - 2 * Q) ** m) / 2 : 1 - (1 - Q) ** m);
const FALLS = [false, true].map((greedy) => Float64Array.from({ length: TOP + 2 }, (_, n) => met(n + 1, greedy)));
const takes = Float64Array.from({ length: TOP + 2 }, (_, n) => met(n, true));

/** How strongly lifted atoms give and greedy ones take, over one pass. */
const rates = (share, greedy) => (greedy ? [N * share * Q, N * (1 - share) * Q] : [N * share * log1p(Q), 0]);
/** What a weak pulse is multiplied by in one pass. `share` of the atoms are lifted. If `greedy`, those below take light. */
export function gain(share, greedy = false) {
  const [give, take] = rates(share, greedy);
  return exp(give - take);
}
/** The photons that atoms add to a weak pulse by themselves, on average. For atoms that are not greedy that is one less than the gain, the least there can be. */
export function spill(share, passes = 1, greedy = false) {
  const [give, take] = rates(share, greedy);
  const more = give - take;
  return abs(more) < 1e-9 ? give * passes : (give * expm1(more * passes)) / more;
}
/** The noise figure: how many times worse the signal to noise of a strong laser beam gets on the way through, for the gain `g` and so many photons by chance. */
export const figure = (g, added) => (1 + 2 * added) / g;
/** Frantz and Nodvik: what comes out of one pass for `n` in, if `g` is the gain for weak light and `full` the photons that make most atoms fall. */
export const emptied = (n, g, full) => full * log1p(g * expm1(n / full));

/**
 * The mean of what comes out, and the shares that stay lifted, atom by atom. Chances are taken at the mean number, which is off a little where there are few photons.
 * @returns {{ out: number, shares: Float64Array, after: number[] }} `after`: the number after each pass
 */
export function mean(n, { share, passes = 1, greedy = false }) {
  const shares = new Float64Array(N).fill(share);
  const after = [];
  for (let k = 0; k < passes; k++) {
    for (let i = 0; i < N; i++) {
      const j = k % 2 ? N - 1 - i : i;
      const [down, up] = [shares[j] * met(n + 1, greedy), greedy ? (1 - shares[j]) * met(n, true) : 0];
      n += down - up;
      shares[j] += up - down;
    }
    after.push(n);
  }
  return { out: n, shares, after };
}
/** The chance that `m` atoms are lifted, each with `share`. */
export function lifted(share) {
  if (share <= 0 || share >= 1) return Array.from({ length: N + 1 }, (_, m) => (m === (share <= 0 ? 0 : N) ? 1 : 0));
  let v = N * log(1 - share);
  return Array.from({ length: N + 1 }, (_, m) => {
    const p = exp(v);
    v += log(((N - m) * share) / ((m + 1) * (1 - share)));
    return p;
  });
}
/**
 * The chance of each number that can come out. It goes from atom to atom: with n photons a lifted one adds a photon by chance, and a greedy one below takes one.
 * Either way photons and lifted atoms together stay as many as they were, so for each such sum the photons alone say how many atoms the next pass finds lifted. They are taken
 * to stand evenly among the others.
 * @param {number[]} start the chance of each number that goes in
 */
export function odds(start, { share, passes = 1, greedy = false }) {
  const many = lifted(share);
  const falls = FALLS[+greedy];
  const all = new Float64Array(TOP + 1);
  const line = new Float64Array(TOP + 2);
  const run = (n0, p, ups, into) => { // one pass of `n0` photons, with the chance p, past `ups` lifted atoms
    let [low, high] = [n0, n0];
    line[n0] = p;
    for (let i = 0; i < N; i++) {
      if (floor(((i + 1) * ups) / N) > floor((i * ups) / N)) {
        for (let n = high; n >= low; n--) {
          const moved = n < TOP ? line[n] * falls[n] : 0;
          line[n + 1] += moved;
          line[n] -= moved;
        }
        if (high < TOP) high++;
      } else if (greedy) {
        for (let n = max(low, 1); n <= high; n++) {
          const moved = line[n] * takes[n];
          line[n - 1] += moved;
          line[n] -= moved;
        }
        if (low > 0) low--;
      }
      while (high > low && line[high] < 1e-9) line[high--] = 0;
      while (low < high && line[low] < 1e-9) line[low++] = 0;
    }
    for (let n = low; n <= high; n++) {
      into[n] += line[n];
      line[n] = 0;
    }
  };
  for (let sum = 0; sum <= N + start.length; sum++) {
    let now = Float64Array.from({ length: TOP + 1 }, (_, n) => (start[n] ?? 0) * (many[sum - n] ?? 0));
    if (now.reduce((s, v) => s + v, 0) < 1e-5) continue;
    for (let k = 0; k < passes; k++) {
      const next = new Float64Array(TOP + 1);
      for (let n = 0; n <= TOP; n++) if (now[n] > 1e-7) run(n, now[n], min(max(sum - n, 0), N), next);
      now = next;
    }
    now.forEach((v, n) => (all[n] += v));
  }
  const whole = all.reduce((s, v) => s + v, 0);
  return Array.from(all, (v) => v / whole);
}
/** The chance of each number in a pulse from a laser, `n` on average, up to twice the most. */
export function poisson(n) {
  const out = [exp(-n)];
  for (let k = 1; k <= 2 * most; k++) out.push((out[k - 1] * n) / k);
  return out;
}

/** One pulse of `n` photons through atoms that the pump has had time for, without the way there: what comes out, and how much of that stems from those that went in. */
export function shoot(n, { share, passes = 1, greedy = false }, random) {
  const up = Array.from({ length: N }, () => random() < share);
  const falls = FALLS[+greedy];
  let own = n;
  for (let k = 0; k < passes; k++) {
    for (let i = 0; i < N; i++) {
      const j = k % 2 ? N - 1 - i : i;
      if (up[j]) {
        if (n >= TOP || random() >= falls[n]) continue;
        up[j] = false;
        if (random() * (n + 1) < own) own++;
        n++;
      } else if (greedy && n && random() < takes[n]) {
        up[j] = true;
        if (random() * n < own) own--;
        n--;
      }
    }
  }
  return [n, own];
}

export class Amplifier {
  time = 0;
  dt = 0;
  pulses = []; // { x, way, went, was, pass, sent, photons: [{ y, dx, own }] }
  strays = [];
  shots = []; // [in, out, of those from the ones that were sent]
  constructor(p, random = Math.random) {
    this.p = p; // share, passes, greedy
    this.random = random;
    const across = N / rows;
    this.atoms = Array.from({ length: N }, (_, i) => ({
      x: from + ((i % across) + 0.5 + 0.8 * (random() - 0.5)) * ((to - from) / across), y: 0.1 + 0.8 * ((floor(i / across) + 0.5 + 0.7 * (random() - 0.5)) / rows), up: random() < p.share, since: -9, fell: -9, by: 0,
    }));
  }
  get lifted() {
    return this.atoms.reduce((n, a) => n + a.up, 0);
  }
  send(n) {
    const { random } = this;
    const photons = Array.from({ length: n }, () => ({ y: 0.12 + 0.76 * random(), dx: 0.03 * (random() - 0.5), own: true }));
    this.pulses.push({ x: -0.04, was: undefined, way: 1, pass: 1, sent: n, photons });
  }
  /** Whether a pulse is on its way through. */
  get busy() {
    return this.pulses.some((it) => !it.out);
  }
  step(dt) {
    this.time += dt;
    this.dt = dt;
    if (!this.busy) this.#pump(dt);
    for (const it of this.pulses) this.#move(it, dt);
    this.pulses = this.pulses.filter((it) => !it.done);
    for (const s of this.strays) s.age += dt;
    this.strays = this.strays.filter((s) => s.age < 0.7);
  }
  /** A real pulse is through in nanoseconds, and the pump takes a millisecond or so to lift the atoms again. So nothing of this goes on while one is inside. */
  #pump(dt) {
    const { atoms, random, p } = this;
    // Without light, `share` of the atoms stay lifted. The emptier they are, the longer the pump takes.
    const lifts = p.share >= 1 ? 1 : 1 - exp((-dt * p.share) / (1 - p.share) / lives);
    const drops = 1 - exp(-dt / lives);
    for (const a of atoms) {
      if (!a.up) {
        if (random() < lifts) Object.assign(a, { up: true, since: this.time, by: 0 });
      } else if (random() < drops) {
        Object.assign(a, { up: false, fell: this.time, by: 1 });
        const angle = 2 * PI * random();
        this.strays.push({ x: a.x, y: a.y, dx: cos(angle), dy: sin(angle), age: 0 });
      }
    }
  }
  #move(it, dt) {
    const { random, p } = this;
    const was = it.x;
    it.x += it.way * speed * dt;
    Object.assign(it, { was, went: it.way });
    if (!it.out) {
      const near = this.atoms.filter((a) => (a.x - was) * it.way > 0 && (a.x - it.x) * it.way <= 0).sort((a, b) => (a.x - b.x) * it.way);
      for (const a of near) this.#meet(it, a, random, p);
      const wall = it.way > 0 ? front : back;
      if ((it.x - wall) * it.way >= 0) {
        if (it.pass < p.passes) {
          it.pass++;
          it.way = -it.way;
          it.x = 2 * wall - it.x;
        } else {
          it.out = true;
          this.shots.push([it.sent, it.photons.length, it.photons.reduce((n, q) => n + q.own, 0)]);
          if (this.shots.length > 400) this.shots.shift();
        }
      }
    }
    if (it.x > 1.08 || it.x < -0.08) it.done = true;
  }
  #meet(it, a, random, p) {
    const n = it.photons.length;
    if (a.up) {
      if (n >= TOP || random() >= FALLS[+Boolean(p.greedy)][n]) return;
      Object.assign(a, { up: false, fell: this.time, by: 2 });
      // Which of them made it fall: one of the n, or nobody. The new one takes after it.
      const which = floor(random() * (n + 1));
      it.photons.push({ y: a.y, dx: 0.03 * (random() - 0.5), own: which < n && it.photons[which].own });
    } else if (p.greedy && n && random() < takes[n]) {
      Object.assign(a, { up: true, since: this.time, by: 3 });
      it.photons.splice(floor(random() * n), 1);
    }
  }
  /** As it stands, or the share `u` of the way from the step before to this one. */
  frame(u = 1) {
    const { time, dt } = this;
    const [ago, whole] = [(1 - u) * dt, speed * dt];
    const place = (it) => {
      if (u === 1 || it.was === undefined) return [it.x, it.way];
      const x = it.was + it.went * whole * u;
      if (it.way === it.went) return [x, it.way];
      const wall = it.went > 0 ? front : back;
      return (x - wall) * it.went > 0 ? [2 * wall - x, it.way] : [x, it.went];
    };
    return {
      atoms: this.atoms.map((a) => [a.x, a.y, a.up ? 1 : 0, max(time - (a.up ? a.since : a.fell) - ago, 0), a.by]),
      pulses: this.pulses.map((it) => ({ at: place(it), sent: it.sent, pass: it.pass, out: Boolean(it.out), photons: it.photons.map((q) => [q.y, q.dx, q.own ? 1 : 0]) })),
      strays: this.strays.map((s) => [s.x, s.y, s.dx, s.dy, max(s.age - ago, 0)]),
      lifted: this.lifted,
    };
  }
}
