// Atoms of both isotopes of helium, shot after shot, landing on a detector. Every shot is drawn from the many-atom state itself, so the
// bunching is there to be counted and is never put in. The wave behind the bosons has colour; the atoms are only counts.

import { qm } from "./kit/qm.js";
import { phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, pixels, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";

const HBAR = qm.units.SI.hbar;
const MASS = { four: 6.6464731e-27, three: 5.0082344e-27 }; // kg
const FIELD = 96; // points of the drawn wave, each way
export const REACH = 2.5; // mm, how far apart pairs are counted
export const BINS = 20;
const SWEEP = 0.55; // of a slow shot, the share in which its atoms arrive

/** The length over which atoms of this mass know of each other, in mm. */
export const lengthOf = (kind, { size, fall }) => 1e3 * qm.hbt.length({ size: 1e-6 * size, t: 1e-3 * fall, m: MASS[kind], hbar: HBAR });

/** Plane waves on a square of side `side` that repeats, each filled `top·e^{−k²l²/2}` on average, so that pairs know of each other over l. */
export function modes({ side, length, top }) {
  const unit = (2 * Math.PI) / side;
  const most = Math.ceil(Math.sqrt(2 * Math.log(1e6)) / (unit * length));
  const list = [];
  for (let i = -most; i <= most; i++) {
    for (let j = -most; j <= most; j++) {
      const filled = top * Math.exp(-(((i * i + j * j) * (unit * length) ** 2) / 2));
      if (filled > 1e-7) list.push([i, j, filled]);
    }
  }
  return { list, most, unit, side };
}
const normal = (random) => Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());
function poisson(mean, random) {
  let n = 0;
  for (let left = mean; ; n++) {
    left += Math.log(1 - random());
    if (left < 0) return n;
  }
}

/** Fermions: each wave holds one atom or none, and the atoms then fall where a Slater determinant of the full ones puts them. */
export function fermions({ list, unit, side }, random) {
  const full = list.filter(([, , filled]) => random() < filled);
  const n = full.length;
  const wave = (x, y) => {
    const v = new Float64Array(2 * n);
    full.forEach(([i, j], k) => {
      const phase = unit * (i * x + j * y);
      v[2 * k] = Math.cos(phase);
      v[2 * k + 1] = Math.sin(phase);
    });
    return v;
  };
  const taken = []; // orthonormal directions that earlier atoms have used up
  const atoms = [];
  while (atoms.length < n) {
    const [x, y] = [side * random(), side * random()];
    const v = wave(x, y);
    const room = n * (1 - random());
    let used = 0;
    for (const e of taken) {
      let [re, im] = [0, 0];
      for (let k = 0; k < 2 * n; k += 2) {
        re += e[k] * v[k] + e[k + 1] * v[k + 1];
        im += e[k] * v[k + 1] - e[k + 1] * v[k];
      }
      used += re * re + im * im;
      if (used >= room) break;
    }
    if (used >= room) continue;
    atoms.push([x, y]);
    for (let pass = 0; pass < 2; pass++) {
      for (const e of taken) {
        let [re, im] = [0, 0];
        for (let k = 0; k < 2 * n; k += 2) {
          re += e[k] * v[k] + e[k + 1] * v[k + 1];
          im += e[k] * v[k + 1] - e[k + 1] * v[k];
        }
        for (let k = 0; k < 2 * n; k += 2) {
          v[k] -= re * e[k] - im * e[k + 1];
          v[k + 1] -= re * e[k + 1] + im * e[k];
        }
      }
    }
    const size = Math.sqrt(v.reduce((s, q) => s + q * q, 0));
    taken.push(v.map((q) => q / size));
  }
  return atoms;
}

/** Bosons: thermal light and thermal atoms alike are a wave with a random amplitude in each mode, and atoms fall by its brightness. */
export function bosons({ list, most, unit, side }, random) {
  const wide = 2 * most + 1;
  const [re, im] = [new Float64Array(wide * wide), new Float64Array(wide * wide)];
  for (const [i, j, filled] of list) {
    const q = (i + most) * wide + j + most;
    re[q] = Math.sqrt(filled / 2) * normal(random);
    im[q] = Math.sqrt(filled / 2) * normal(random);
  }
  const turns = (x) => Float64Array.from({ length: 2 * wide }, (_, k) => (k % 2 ? Math.sin : Math.cos)(unit * ((k >> 1) - most) * x));
  /** The wave along a line of constant x, as amplitudes of its waves in y. */
  const line = (ex) => {
    const out = new Float64Array(2 * wide);
    for (let i = 0, q = 0; i < wide; i++) {
      const [c, s] = [ex[2 * i], ex[2 * i + 1]];
      for (let j = 0; j < wide; j++, q++) {
        out[2 * j] += c * re[q] - s * im[q];
        out[2 * j + 1] += c * im[q] + s * re[q];
      }
    }
    return out;
  };
  const at = (row, ey) => {
    let [a, b] = [0, 0];
    for (let j = 0; j < 2 * wide; j += 2) {
      a += row[j] * ey[j] - row[j + 1] * ey[j + 1];
      b += row[j] * ey[j + 1] + row[j + 1] * ey[j];
    }
    return [a, b];
  };
  const places = Array.from({ length: FIELD }, (_, i) => turns(((i + 0.5) * side) / FIELD));
  const field = new Float32Array(2 * FIELD * FIELD); // its mean square is the mean number of atoms
  const bright = new Float64Array(FIELD * FIELD);
  let mean = 0;
  places.forEach((ex, i) => {
    const row = line(ex);
    places.forEach((ey, j) => {
      const q = i * FIELD + j;
      const [a, b] = at(row, ey);
      field[2 * q] = a;
      field[2 * q + 1] = b;
      mean += bright[q] = (a * a + b * b) / FIELD ** 2;
    });
  });
  // More atoms than there are, cell by cell, and then only those that the wave's true brightness at their place lets through.
  const atoms = [];
  for (let i = 0; i < FIELD; i++) {
    for (let j = 0; j < FIELD; j++) {
      let top = 0.03 * (mean / FIELD ** 2);
      for (const di of [FIELD - 1, 0, 1]) for (const dj of [FIELD - 1, 0, 1]) top = Math.max(top, 1.3 * bright[((i + di) % FIELD) * FIELD + ((j + dj) % FIELD)]);
      for (let n = poisson(top, random); n > 0; n--) {
        const [x, y] = [((i + random()) * side) / FIELD, ((j + random()) * side) / FIELD];
        const [a, b] = at(line(turns(x)), turns(y));
        if (random() * top * FIELD ** 2 < a * a + b * b) atoms.push([x, y]);
      }
    }
  }
  // They came cell by cell, but no atom lands before another, so mix them before anyone watches them arrive.
  for (let i = atoms.length - 1; i > 0; i--) {
    const j = Math.floor((i + 1) * random());
    [atoms[i], atoms[j]] = [atoms[j], atoms[i]];
  }
  return { atoms, field };
}

/** Pairs by distance on a square that repeats. */
export function pairs(atoms, side, bins = BINS) {
  const out = new Array(bins).fill(0);
  for (let i = 1; i < atoms.length; i++) {
    for (let j = 0; j < i; j++) {
      const [dx, dy] = [0, 1].map((k) => {
        const d = Math.abs(atoms[i][k] - atoms[j][k]);
        return Math.min(d, side - d);
      });
      const bin = Math.floor((Math.hypot(dx, dy) * bins) / REACH);
      if (bin < bins) out[bin]++;
    }
  }
  return out;
}

export class Shots {
  t = 0;
  done = 0;
  constructor(params, { random = Math.random } = {}) {
    this.params = params;
    this.random = random;
    this.length = { four: lengthOf("four", params), three: lengthOf("three", params) };
    this.side = Math.min(16, 30 * this.length.three); // mm; tighter correlations are looked at from closer, so that a shot stays countable
    const top = params.crowd / 100;
    // The same number of atoms of each kind on the same area, so that nothing but their kind tells the two pictures apart.
    this.three = modes({ side: this.side, length: this.length.three, top });
    this.four = params.four === "condensate" ? null : modes({ side: this.side, length: this.length.four, top: top * (this.length.four / this.length.three) ** 2 });
    this.mean = {
      three: this.three.list.reduce((s, [, , f]) => s + f, 0),
      four: (this.four ?? this.three).list.reduce((s, [, , f]) => s + f, 0),
    };
    this.bins = params.bins;
    this.tally = {};
    for (const k of ["four", "three"]) this.tally[k] = { atoms: 0, sum: new Array(this.bins).fill(0), squares: new Array(this.bins).fill(0) };
    this.#next();
  }
  set(params, changed) {
    if (changed.some((k) => k !== "rate")) return false;
    this.params = params;
    return true;
  }
  #next() {
    this.last = this.shot;
    const { random, side } = this;
    let four;
    if (this.four) four = bosons(this.four, random);
    else {
      // Every atom of a condensate is in the one wave, which has one phase and is equally bright everywhere here.
      const phase = 2 * Math.PI * random();
      const size = Math.sqrt(this.mean.four);
      const field = new Float32Array(2 * FIELD * FIELD).map((_, k) => size * (k % 2 ? Math.sin(phase) : Math.cos(phase)));
      four = { atoms: Array.from({ length: poisson(this.mean.four, random) }, () => [side * random(), side * random()]), field };
    }
    const blur = this.params.blur / 1000;
    const caught = this.params.caught / 100;
    const seen = (atoms) => (caught < 1 ? atoms.filter(() => random() < caught) : atoms).map((p) => p.map((v) => (((v + (blur ? blur * normal(random) : 0)) % side) + side) % side));
    this.shot = { four: seen(four.atoms), three: seen(fermions(this.three, random)), field: four.field };
  }
  advance(by) {
    this.t += by;
    while (this.done < Math.floor(this.t + 1e-9)) {
      this.done++;
      for (const k of ["four", "three"]) {
        const found = pairs(this.shot[k], this.side, this.bins);
        this.tally[k].atoms += this.shot[k].length;
        found.forEach((v, i) => {
          this.tally[k].sum[i] += v;
          this.tally[k].squares[i] += v * v;
        });
      }
      this.#next();
    }
  }
  /** g⁽²⁾ in each bin with its error, from how much the shots differ among themselves. */
  measured(kind) {
    const { atoms, sum, squares } = this.tally[kind];
    const n = this.done;
    if (n < 3 || !atoms) return sum.map(() => ({ value: null, error: null }));
    return sum.map((s, i) => {
      const area = Math.PI * (REACH / this.bins) ** 2 * ((i + 1) ** 2 - i ** 2);
      const alone = ((atoms / n / this.side) ** 2 * area) / 2; // pairs in a shot if the atoms were strangers
      const spread = Math.max(squares[i] / n - (s / n) ** 2, (s + 1) / (n * n));
      return { value: s / n / alone, error: Math.sqrt(spread / (n - 1)) / alone };
    });
  }
  frame() {
    const { t, done, side, length, params } = this;
    const s = t - done;
    const early = params.rate === 1 && s < 0.04 && this.last;
    const shot = early ? this.last : this.shot;
    const field = shot.field.slice();
    return {
      shots: done, side, length, field, shown: early || params.rate > 1 ? 1 : Math.min(1, s / SWEEP), four: shot.four, three: shot.three, mean: this.mean.three,
      measured: { four: this.measured("four"), three: this.measured("three") }, bright: this.mean.four, spare: [field],
    };
  }
}

const SIGNS = { thermal: "bosons", condensate: "coherent" };
const curve = (kind, { four, blur }, length) => (d) => qm.hbt.g2(d, { length: length[kind], statistics: kind === "three" ? "fermions" : SIGNS[four], blur: blur / 1000, axes: 2 });
/** The same, averaged over a bin as the counts are. */
export const inBin = (g, i, bins = BINS) => {
  const [a, b] = [(i * REACH) / bins, ((i + 1) * REACH) / bins];
  let [sum, all] = [0, 0];
  for (let k = 0; k < 16; k++) {
    const d = a + ((k + 0.5) * (b - a)) / 16;
    sum += d * g(d);
    all += d;
  }
  return sum / all;
};
const NEAR = 10; // the share of the distances that counts as near, as one part in so many
/** The first quarter of a correlation length or so, as one number: nearest neighbours against strangers. */
const close = (measured) => {
  const used = measured.slice(0, measured.length / NEAR).filter((m) => m.value !== null);
  if (!used.length) return null;
  const weights = used.map((_, i) => 2 * i + 1);
  const all = weights.reduce((a, b) => a + b, 0);
  return { value: used.reduce((s, m, i) => s + weights[i] * m.value, 0) / all, error: Math.sqrt(used.reduce((s, m, i) => s + (weights[i] * m.error) ** 2, 0)) / all };
};

export default define({
  name: "hanbury-brown-twiss",
  title: "Hanbury Brown–Twiss",
  thumb: { from: 0, to: 40, seconds: 6, hold: 1, params: { rate: 10 }, width: 520 },
  line: "Helium-4 atoms land in clumps, and helium-3 atoms keep their distance.",
  params: {
    four: choice("The helium-4", [["thermal", "Just above condensing"], ["condensate", "A condensate"]], "thermal"),
    rate: choice("Shots each second", [[1, "1"], [10, "10"]], 1),
    size: range("Size of the source", [8, 18, 0.5], 12, { text: (v) => `${v.toFixed(1)} µm` }),
    fall: range("Time they fall", [250, 500, 1], 358, { text: (v) => `${Math.round(v)} ms` }),
    crowd: range("How full the fullest helium-3 state is", [20, 100, 1], 90, { text: (v) => `${Math.round(v)}%`, note: "A state holds one fermion at most, so this is the chance to find one in the state that is likeliest to have it. At 45% half as many atoms land in each shot as at 90%. The curves stay where they are, and take longer to show." }),
    blur: range("Blur of the detector", [0, 500, 10], 0, { text: (v) => `${Math.round(v)} µm` }),
    caught: range("Atoms that the detector catches", [10, 100, 1], 100, {
      advanced: true, text: (v) => `${Math.round(v)}%`, note: "Losing atoms leaves the curves where they are. There are fewer pairs to count, so it takes more shots.",
    }),
    bins: choice("Distances to sort the pairs into", [[10, "10"], [20, "20"], [40, "40"]], BINS, { advanced: true, whole: true, note: "Narrower ones follow the curves better, with fewer pairs in each." }),
  },
  presets: { "A bigger source": { size: 18 }, "Blurred away": { blur: 400 }, "Condense the helium-4": { four: "condensate", rate: 10 } },
  shape: "tall",
  clock: { unit: "shots", step: 1, pace: (p) => p.rate, most: 2 },
  still: 60.9,
  heavy: true,
  simulate: (p, { random }) => new Shots(p, { random }),
  readings: ({ shots, length, measured }) => ({ shots, lengthFour: length.four, lengthThree: length.three, four: close(measured.four)?.value ?? null, three: close(measured.three)?.value ?? null }),

  pictures: {
    stage: canvas(draw, { label: "Two squares of a detector. On the left helium-4 atoms land in clumps on a patchy coloured wave, on the right helium-3 atoms land spread out. Beside them, how often two atoms land at each distance, against unrelated ones." }),
  },

  words: [STORY, "Hanbury Brown and Twiss first saw this with starlight, and sized up a star by it. Here the smaller the source, the farther apart two atoms can land and still know of each other."],
  tell: ({ shots, length, measured }, p) => {
    const [a, b] = [close(measured.four), close(measured.three)];
    const told = (m) => (m ? `${m.value.toFixed(2)} ± ${m.error.toFixed(2)}` : "after a few shots");
    const near = p.bins / NEAR;
    const goal = (kind) => (Array.from({ length: near }, (_, i) => (2 * i + 1) * inBin(curve(kind, p, length), i, p.bins)).reduce((x, y) => x + y) / near ** 2).toFixed(2);
    return {
      story: p.four !== "condensate" && p.blur >= length.four * 750
        ? "The detector smears each atom by as much as the atoms know of each other. The clumps and the gaps are still there, but hardly show. This is why the first experiments with helium saw only a few per cent."
        : p.four === "condensate"
          ? "In a condensate every atom is in the same wave, with one phase throughout. There are no brighter patches to land in, so its atoms fall like raindrops, independent of each other. The helium-3 still spreads out."
          : "Two helium-4 atoms are bosons and like to land together. Two helium-3 atoms are fermions and never land in the same place. Nothing pushes or pulls them: the atoms do not touch on the way down.",
      figure: [a ? a.value.toFixed(2) : "–", `helium-4 pairs within ${(REACH / NEAR).toFixed(2)} mm, for each pair of strangers`],
      key: "White dots are atoms. The colour behind the helium-4 is the wave they are drawn from, a new one in every shot. No detector sees it.",
      rows: [
        ["Helium-4, counted", `${told(a)}, expected ${goal("four")}`],
        ["Helium-3, counted", `${told(b)}, expected ${goal("three")}`],
        ["Correlation length, helium-4", p.four === "condensate" ? "none" : `${length.four.toFixed(2)} mm`],
        ["Correlation length, helium-3", `${length.three.toFixed(2)} mm`],
        ["Shots so far", count(shots)],
      ],
    };
  },
  notes: [
    ["How a shot is made", "The atoms are an ideal gas, and each shot is one draw from its full many-atom state. For helium-3 every plane wave holds one atom or none, and the places follow from the Slater determinant of the full ones. For helium-4 every plane wave has a random amplitude, and atoms fall by the brightness of the sum. The curves are $1 \\pm \\exp(-d^2/l^2)$, and nothing in the draws knows about them."],
    ["The length", "Two atoms know of each other over $l = \\hbar t/(ms)$, with $t$ the time they fall, $m$ the mass and $s$ the size of the source. Helium-3 is lighter, so its length is $4/3$ of that of helium-4. The settings start near those of Jeltes and others, who compared the two isotopes in 2007 (Nature 445, 402): a source 12 µm across that falls 63 cm. Schellekens and others saw the helium-4 bunch, and a condensate not, in 2005 (Science 310, 648)."],
    ["What is left out", "The squares show one thin slice in time from the middle of the cloud, as if the cloud were even there, and their edges wrap round. All the helium-3 has its spin the same way. Real clouds are far less crowded, so there are fewer pairs to count, but the curves are the same. The crowding of the helium-4 is set to give as many atoms as the helium-3."],
  ],
});

function draw(c, { frame, params, w, h, theme, keep, room }) {
  const { side, field, shown, length, measured, bright } = frame;
  const small = w < 620;
  const stacked = w < 1.25 * h;
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - 26 - room;
  const top = 28;
  const gap = small ? 12 : 24;
  // Two squares and a chart: all in a row where there is room, and the chart below them where there is not.
  const square = stacked ? Math.min((w - 2 * gutter - gap) / 2, (bottom - top) * 0.56) : Math.min(bottom - top, (w - 2 * gutter) * 0.32);
  const y0 = stacked ? top : top + (bottom - top - square) / 2;
  const from = stacked ? (w - 2 * square - gap) / 2 : gutter;
  const { light, ground } = theme;
  c.font = `13px ${SANS}`;
  [["four", params.four === "condensate" && square > 170 ? "Helium-4, condensed" : "Helium-4", from], ["three", "Helium-3", from + square + gap]].forEach(([kind, name, x0]) => {
    c.fillStyle = theme.soft;
    c.textAlign = "left";
    c.fillText(name, x0, y0 - 10);
    if (kind === "four") {
      pixels(c, {
        width: FIELD, height: FIELD, at: [x0, y0, square, square], keep: (keep.wave ??= {}),
        fill: (out) => {
          for (let q = 0; q < FIELD * FIELD; q++) {
            const [i, j] = [q % FIELD, Math.floor(q / FIELD)]; // x runs across and y up
            const k = 2 * (i * FIELD + (FIELD - 1 - j));
            const [re, im] = [field[k], field[k + 1]];
            const glow = 0.62 * (1 - Math.exp((-0.9 * (re * re + im * im)) / bright));
            phaseColour(re, im).forEach((v, n) => (out[4 * q + n] = encode(ground[n] - glow * (light ? 1.25 : 1) * (ground[n] - v))));
            out[4 * q + 3] = 255;
          }
        },
      });
    }
    c.strokeStyle = theme.rule;
    c.lineWidth = 1;
    c.strokeRect(x0, y0, square, square);
    const atoms = frame[kind];
    const r = Math.min(3.4, Math.max(1.6, square / 95));
    for (let n = 0; n < atoms.length * shown; n++) {
      const [x, y] = atoms[n];
      const p = [x0 + (x / side) * square, y0 + square - (y / side) * square];
      if (kind === "four") disc(c, ...p, r + 1.2, theme.paper);
      disc(c, ...p, r, theme.strong);
    }
  });
  const ruler = side >= 8 ? 2 : 1;
  const long = (ruler / side) * square;
  const end = from + 2 * square + gap;
  polyline(c, [[end - long, y0 + square + 10], [end, y0 + square + 10]], theme.soft, 2);
  c.fillStyle = theme.soft;
  c.textAlign = "right";
  c.textBaseline = "middle";
  c.fillText(`${ruler} mm`, end - long - 8, y0 + square + 11);

  // Pairs at each distance, against strangers.
  const left = stacked ? gutter + 26 : end + (small ? 36 : 64);
  const right = w - gutter - 4;
  const roof = stacked ? y0 + square + 48 : y0;
  const base = stacked ? bottom : y0 + square;
  const x = (d) => left + (d / REACH) * (right - left);
  const y = (g) => base - (Math.min(g, 2.3) / 2.3) * (base - roof);
  for (const g of [0, 1, 2]) {
    c.fillText(String(g), left - 8, y(g));
    polyline(c, [[left, y(g)], [right, y(g)]], g === 1 ? theme.rule : theme.line, 1, g === 1 ? [5, 5] : []);
  }
  c.textAlign = "left";
  c.textBaseline = "alphabetic";
  c.fillText(right - left > 170 ? "Pairs, against strangers" : "Pairs", left, roof - 10);
  for (const kind of ["four", "three"]) {
    const g = curve(kind, params, length);
    polyline(c, Array.from({ length: 101 }, (_, i) => [x((i * REACH) / 100), y(g((i * REACH) / 100))]), kind === "four" ? theme.strong : theme.soft, 1.5);
    measured[kind].forEach((m, i) => {
      if (m.value === null) return;
      const at = x(((i + 0.5) * REACH) / measured[kind].length);
      if (m.value - m.error < 2.3) polyline(c, [[at, y(m.value + m.error)], [at, y(Math.max(m.value - m.error, 0))]], kind === "four" ? theme.strong : theme.soft, 1.5);
      if (m.value > 2.3) return;
      if (kind === "four") disc(c, at, y(m.value), small ? 2.4 : 3.2, theme.strong);
      else disc(c, at, y(m.value), small ? 2.4 : 3.2, theme.paper, theme.soft, 1.5);
    });
  }
  c.textBaseline = "middle";
  const [high, low] = [y(curve("four", params, length)(0.12 * REACH)), y(curve("three", params, length)(0.1 * REACH))];
  c.textAlign = "left";
  if (right - left > 170) {
    c.fillStyle = theme.ink;
    c.fillText("helium-4", x(0.3 * REACH), Math.min(high, y(1) - 26));
    c.fillStyle = theme.soft;
    c.fillText("helium-3", x(0.3 * REACH), Math.max(low, y(1) + 26));
  }
  c.textAlign = "center";
  for (const d of [0, 1, 2]) c.fillText(d && (right - left > 170 || d === 2) ? `${d} mm` : String(d), x(d), base + 14);
}
const encode = (v) => 255 * (v <= 0.0031308 ? 12.92 * Math.max(v, 0) : 1.055 * Math.min(v, 1) ** (1 / 2.4) - 0.055);
