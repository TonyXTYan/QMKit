// A magneto-optical trap, atom by atom: six beams of light on a line of width Γ, a field that grows from 0 in every direction, and atoms that are points and are
// kicked by single photons. Lengths are in mm and times in ms, so speeds are in m/s. docs/laser-cooling.md derives it all and says where it stops being right.

const { PI, abs, cbrt, cos, exp, floor, log, max, min, round, sin, sqrt } = Math;

/** ħ, the Boltzmann constant and the atomic mass constant (CODATA 2022) in u, mm and ms, with temperatures in µK, and Bohr's magneton over ħ in rad/ms for a gauss. */
export const HBAR = 6.350779953e-5;
export const KB = 8.31446262e-3;
const MAGNETON = 8794.10006;
const GRAVITY = 9.81e-3; // mm/ms²

/**
 * Atoms with a line that light can turn round again and again: its wavelength in nm, how often an excited atom glows, in 1/ms, and the mass in u. On all four the light
 * that turns round best shifts by one Bohr magneton in a field. `pace` is how many ms of the trap are a second of the film, and `top` the fastest that
 * the picture of the speeds shows, in linewidths of Doppler shift.
 *   Rubidium and sodium: D. A. Steck, Rubidium 87 D Line Data and Sodium D Line Data.   Strontium: lifetime 5.263 ns, Yasuda et al., Phys. Rev. A 73, 011403 (2006).
 *   Helium in its state 2³S₁, on the line to 2³P₂: 1.022·10⁷ a second, Courtade et al., Eur. Phys. J. D 21, 25 (2002).
 */
export const ATOMS = {
  rubidium: { words: "Rubidium-87", wave: 780.241209686, rate: 38117, mass: 86.90918052, pace: 1.6, top: 14.5 },
  helium: { words: "Helium-4, metastable", wave: 1083.331, rate: 10220, mass: 4.002603254, pace: 0.32, top: 44 },
  strontium: { words: "Strontium-88", wave: 460.862, rate: 190006, mass: 87.9056123, pace: 0.4, top: 14.5 },
  sodium: { words: "Sodium-23", wave: 589.1583264, rate: 61542, mass: 22.98976928, pace: 0.45, top: 14.5 },
};
/** What pairs of metastable helium do to each other, in mm³/ms: with one of them excited, Tol et al. (1999), and in the dark, Stas et al. (2006). Both atoms are gone. */
const PENNING = { bright: 1e-7, dark: 1.6e-10 };

/** What follows from an atom's line: its wave number, the speed that one photon gives, the lowest temperature of Doppler cooling, the speed that shifts the line by its own width. */
export function lineOf(name) {
  const { wave, rate, mass, ...rest } = ATOMS[name];
  const k = (2e6 * PI) / wave;
  const recoil = (HBAR * k) / mass;
  return {
    ...rest, name, wave, rate, mass, k, recoil,
    coldest: (HBAR * rate) / (2 * KB), // µK
    slow: rate / k, // m/s
    hardest: (recoil * rate) / 2, // mm/ms², the strongest push that light can give
    isat: (PI * 6.62607015e-34 * 299792458 * rate * 1e3) / (3 * (wave * 1e-9) ** 3) / 10, // mW/cm²
    pairs: name === "helium" ? PENNING : null,
  };
}

/**
 * The light and the field: `detuning` in linewidths, `power` of each beam against the saturation intensity, `gradient` along the coils' axis z in G/cm, half of that across
 * it, `waist` the radius in mm at which a beam has 1/e² of its brightness.
 */
export class Light {
  /** Rates of the last atom asked for, against Γ: the beams that push along +x, −x, +y, −y, +z and −z. */
  beams = new Float64Array(6);
  #s = new Float64Array(18);
  #d = new Float64Array(18);
  #of = new Uint8Array(18);
  constructor(line, settings) {
    this.line = line;
    this.set(settings);
  }
  set({ detuning, power, gradient, waist }) {
    Object.assign(this, { detuning, power, gradient, waist, doppler: this.line.k / this.line.rate, zeeman: (MAGNETON * gradient) / 10 / this.line.rate });
  }
  /**
   * How often an atom here takes a photon from each beam, against Γ, and their sum. A beam is split into the three polarisations about the field at the atom, each with a line
   * of its own. Beams saturate the atom together as far as it sees them at one frequency, which a line of width √(1 + S/2) decides, S being all of them.
   */
  at(x, y, z, vx, vy, vz) {
    const { beams, power, zeeman, doppler, detuning, waist } = this;
    const [s, d, of] = [this.#s, this.#d, this.#of];
    const bx = -0.5 * zeeman * x;
    const by = -0.5 * zeeman * y;
    const bz = zeeman * z;
    const b = sqrt(bx * bx + by * by + bz * bz);
    const w = -2 / (waist * waist);
    let n = 0;
    let whole = 0;
    let [least, most] = [Infinity, -Infinity];
    for (let axis = 0; axis < 3; axis++) {
      const off = axis === 0 ? y * y + z * z : axis === 1 ? x * x + z * z : x * x + y * y;
      const bright = power * exp(w * off);
      if (bright < 1e-6) continue;
      whole += 2 * bright;
      const along = b > 1e-12 ? (axis === 0 ? bx : axis === 1 ? by : bz) / b : axis === 2 ? 1 : 0;
      const shift = doppler * (axis === 0 ? vx : axis === 1 ? vy : vz);
      const flat = (0.5 * (1 - along * along)) * bright;
      const turn = axis === 2 ? along : -along; // the light turns one way on the axis of the coils and the other way across it
      const up = 0.25 * (1 + turn) * (1 + turn) * bright;
      const down = 0.25 * (1 - turn) * (1 - turn) * bright;
      for (let side = 0; side < 2; side++) {
        const seen = detuning + (side ? shift : -shift);
        for (let q = -1; q <= 1; q++) {
          const part = q === 0 ? flat : (q > 0) === (side === 0) ? up : down;
          if (part < 1e-5 * power) continue;
          const at = seen - q * b;
          s[n] = part;
          d[n] = at;
          of[n++] = 2 * axis + side;
          if (at < least) least = at;
          if (at > most) most = at;
        }
      }
    }
    beams.fill(0);
    let all = 0;
    const narrow = 4 / (1 + whole / 2);
    if ((most - least) ** 2 * narrow < 0.04) { // a slow atom near the middle: the sum below, to the second order in the differences
      let [m0, m1, m2] = [0, 0, 0];
      for (let i = 0; i < n; i++) {
        m0 += s[i];
        m1 += s[i] * d[i];
        m2 += s[i] * d[i] * d[i];
      }
      for (let i = 0; i < n; i++) {
        const one = (0.5 * s[i]) / (1 + m0 - narrow * (d[i] * (d[i] * m0 - 2 * m1) + m2) + 4 * d[i] * d[i]);
        beams[of[i]] += one;
        all += one;
      }
      return all;
    }
    for (let i = 0; i < n; i++) {
      let full = 0;
      for (let j = 0; j < n; j++) {
        const off = d[i] - d[j];
        full += s[j] / (1 + narrow * off * off);
      }
      const one = (0.5 * s[i]) / (1 + full + 4 * d[i] * d[i]);
      beams[of[i]] += one;
      all += one;
    }
    return all;
  }
  /** The push along x on an atom on that axis, in mm/ms². */
  push(x, v) {
    this.at(x, 0, 0, v, 0, 0);
    return this.line.recoil * this.line.rate * (this.beams[0] - this.beams[1]);
  }
}

/** The temperature in µK at which kicks and friction balance for atoms at rest in the middle: kT = ħΓ (1 + S + 4δ²) / 8|δ|, with S = 6 beams and δ in linewidths. */
export const balance = (line, { detuning, power }) => (detuning < 0 ? (line.coldest * (1 + 6 * power + 4 * detuning * detuning)) / (-4 * detuning) : null);
/** The detuning at which that is lowest, for this power, and the temperature there against the lowest of all. */
export const best = (power) => ({ detuning: -sqrt(1 + 6 * power) / 2, ratio: sqrt(1 + 6 * power) });

/** The longest step in time that follows an atom well: a fifth of the time in which its light can change its speed by half a linewidth. */
const stepOf = (line) => (0.2 * line.mass) / (HBAR * line.k * line.k);
export const EDGE = 24; // mm: atoms come in here, and are lost beyond

/**
 * Whether an atom that comes along the middle of the beam from the left at this speed is stopped before it is through, without the chance in the kicks. A step takes it no further than
 * 0.15 mm and changes its speed by no more than 0.03 linewidths of Doppler shift. An atom that is still on its way after the last step has not been stopped.
 */
export function stops(light, speed) {
  const { slow } = light.line;
  let [x, v] = [-EDGE, speed];
  for (let n = 0; n < 6000 && x < EDGE; n++) {
    const push = light.push(x, v);
    const dt = min(0.15 / v, (0.03 * slow) / max(abs(push), 1e-12));
    v += push * dt;
    x += v * dt;
    if (v < 0.05 * slow) return true;
  }
  return false;
}
/** The fastest atom that is stopped, in m/s. */
export function fastest(light) {
  const { line } = light;
  if (light.detuning >= 0 || !stops(light, 0.1 * line.slow)) return 0;
  let [low, high] = [0.1 * line.slow, 60 * line.slow];
  while (high - low > 0.02 * line.slow) {
    const mid = (low + high) / 2;
    if (stops(light, mid)) low = mid;
    else high = mid;
  }
  return low;
}

export const NEAR = 5; // mm: held is what is nearer to the middle than this, and slower than shifts the line by its own width
const CELL = 0.06; // mm: helium atoms meet if they share a cell of this size, small beside any cloud

/** The atoms, each a point that single photons push about. `random` is where all chance comes from, and each dot stands for `weight` atoms when they meet each other. */
export class Cloud {
  n = 0;
  steps = 0;
  caught = 0; // that have been held at any time
  lost = { away: 0, pairs: 0, gas: 0 };
  constructor(light, random, { most = 700, weight = 1, gas = 0 } = {}) {
    Object.assign(this, { light, random, most, weight, gas, dt: stepOf(light.line) });
    this.at = new Float64Array(6 * most); // x, y, z, vx, vy, vz
    this.glow = new Float64Array(most); // the share of the time that it is excited
    this.held = new Uint8Array(most); // 0 never, 1 now, 2 no longer
  }
  add(...it) {
    if (this.n === this.most) return;
    this.at.set(it, 6 * this.n);
    this.glow[this.n] = 0;
    this.held[this.n++] = 0;
  }
  #drop(i) {
    const last = --this.n;
    if (i === last) return;
    this.at.copyWithin(6 * i, 6 * last, 6 * last + 6);
    this.glow[i] = this.glow[last];
    this.held[i] = this.held[last];
  }
  /** Two numbers from the bell curve of width 1. */
  #pair() {
    const r = sqrt(-2 * log(1 - this.random()));
    const a = 2 * PI * this.random();
    return [r * cos(a), r * sin(a)];
  }
  /** Goes on for so many steps, with the light on or, in the `dark`, only falling. */
  run(steps, dark = false) {
    const { at, glow, light, dt, random } = this;
    const { recoil, rate } = light.line;
    const { beams } = light;
    for (let i = this.n - 1; i >= 0; i--) {
      const p = 6 * i;
      let [x, y, z, vx, vy, vz] = [at[p], at[p + 1], at[p + 2], at[p + 3], at[p + 4], at[p + 5]];
      let share = 0;
      for (let n = 0; n < steps; n++) {
        vz -= GRAVITY * dt;
        if (!dark) {
          const all = light.at(x, y, z, vx, vy, vz);
          share += all;
          const photons = all * rate * dt;
          if (photons < 6) {
            // One by one: how many, which beam each came from, and where it went.
            let many = 0;
            for (let u = random(), one = exp(-photons); u > one && many < 60; one *= photons / many) {
              u -= one;
              many++;
            }
            for (; many > 0; many--) {
              let pick = random() * all;
              let beam = 0;
              while (beam < 5 && (pick -= beams[beam]) > 0) beam++;
              const push = beam & 1 ? -recoil : recoil;
              if (beam < 2) vx += push;
              else if (beam < 4) vy += push;
              else vz += push;
              const up = 2 * random() - 1;
              const flat = recoil * sqrt(1 - up * up);
              const turn = 2 * PI * random();
              vx += flat * cos(turn);
              vy += flat * sin(turn);
              vz += recoil * up;
            }
          } else {
            // Too many to follow: their mean, and a spread as large as theirs. A third of what goes out counts for each direction.
            const each = rate * dt;
            const [a, b] = this.#pair();
            const [c] = this.#pair();
            vx += recoil * (each * (beams[0] - beams[1]) + a * sqrt(each * (beams[0] + beams[1]) + photons / 3));
            vy += recoil * (each * (beams[2] - beams[3]) + b * sqrt(each * (beams[2] + beams[3]) + photons / 3));
            vz += recoil * (each * (beams[4] - beams[5]) + c * sqrt(each * (beams[4] + beams[5]) + photons / 3));
          }
        }
        x += vx * dt;
        y += vy * dt;
        z += vz * dt;
      }
      glow[i] = share / steps;
      if (x * x > EDGE * EDGE * 1.002 || y * y > EDGE * EDGE || z * z > EDGE * EDGE) {
        if (this.held[i]) this.lost.away++;
        this.#drop(i);
        continue;
      }
      at[p] = x;
      at[p + 1] = y;
      at[p + 2] = z;
      at[p + 3] = vx;
      at[p + 4] = vy;
      at[p + 5] = vz;
      const inside = x * x + y * y + z * z < NEAR * NEAR && vx * vx + vy * vy + vz * vz < light.line.slow ** 2;
      if (inside && !this.held[i]) this.caught++;
      if (inside) this.held[i] = 1;
      else if (this.held[i]) this.held[i] = 2;
    }
    this.steps += steps;
    this.#bump(steps * dt);
  }
  /** Atoms that a warm one of the gas around has hit, and pairs of helium atoms that have destroyed each other, over a time in ms. */
  #bump(time) {
    const { random, gas, light: { line: { pairs } } } = this;
    if (gas > 0) for (let i = this.n - 1; i >= 0; i--) {
      if (this.held[i] === 1 && random() < gas * time) {
        this.lost.gas++;
        this.#drop(i);
      }
    }
    if (!pairs || this.n < 2) return;
    // Larger cells where a pair would be all but sure to go in one step: a chance that stays below a third is as good as a rate.
    const cell = max(CELL, cbrt((3 * pairs.bright * this.weight * time) / 2));
    const cells = new Map();
    for (let i = 0; i < this.n; i++) {
      const [a, b, c] = [0, 1, 2].map((k) => floor((this.at[6 * i + k] + 32) / cell));
      const key = (a * 2048 + b) * 2048 + c;
      if (cells.has(key)) cells.get(key).push(i);
      else cells.set(key, [i]);
    }
    const gone = new Set();
    for (const list of cells.values()) {
      for (let a = 0; a < list.length; a++) {
        for (let b = 0; b < a; b++) {
          const [i, j] = [list[a], list[b]];
          if (gone.has(i) || gone.has(j)) continue;
          const [p, q] = [this.glow[i], this.glow[j]];
          // dn/dt = −βn² with β = 2K pₛpₚ + β₀pₛ² takes two atoms at a time, so each pair in a cell goes at β/V, times the atoms that a dot stands for.
          const beta = pairs.bright * (p * (1 - q) + q * (1 - p)) + pairs.dark * (1 - p) * (1 - q);
          if (random() < (beta * this.weight * time) / cell ** 3) gone.add(i).add(j);
        }
      }
    }
    for (const i of [...gone].sort((a, b) => b - a)) {
      this.lost.pairs++;
      this.#drop(i);
    }
  }
  /** What there is to read off the atoms held: how many, how warm in µK, how wide in mm, and how dense in the middle, in atoms a cm³. */
  read() {
    const { at, n, held, light: { line } } = this;
    const sum = new Float64Array(6);
    const square = new Float64Array(6);
    let many = 0;
    let glow = 0;
    for (let i = 0; i < n; i++) {
      if (held[i] !== 1) continue;
      many++;
      glow += this.glow[i];
      for (let k = 0; k < 6; k++) {
        const v = at[6 * i + k];
        sum[k] += v;
        square[k] += v * v;
      }
    }
    if (many < 2) return { many, kelvin: null, size: null, dense: 0, excited: many ? glow / many : 0, middle: [0, 0, 0] };
    const spread = Array.from(square, (v, k) => max(v / many - (sum[k] / many) ** 2, 0) * (many / (many - 1)));
    const size = spread.slice(0, 3).map(sqrt);
    return {
      many, size, excited: glow / many, middle: [0, 1, 2].map((k) => sum[k] / many),
      kelvin: (line.mass * (spread[3] + spread[4] + spread[5])) / (3 * KB),
      dense: (1e3 * many * this.weight) / ((2 * PI) ** 1.5 * max(size[0] * size[1] * size[2], 1e-9)),
    };
  }
}
