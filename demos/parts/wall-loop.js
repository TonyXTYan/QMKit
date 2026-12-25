// One loop for a particle φ that meets one or two thin walls, to first order in µ². φ can give off a second kind of particle Φ, of mass M, and take it back: the coupling
// is −(µ/2)Φφ², and Φ does not feel the wall. Units: ħ = c = 1 and φ's mass is 1. docs/field-tunnelling.md derives all of this.
//
// The diagrams are those of Zielinski, Simenel and McGlynn, Eur. Phys. J. C 84, 967 (2024), whose equation (22) is `spread` + `stronger` here. That paper has no numbers to
// compare with. These are QMKit's own, and parked: docs/field-tunnelling.md says what we don't understand.
//
// Waves that are alike on both sides of the middle, and those that are opposite, go their own ways, so a loop can only turn the phase of each: by −⟨K⟩/2p, where K is the
// loop between two waves that the wall has already bent. K is real below E = 1 + M, where no Φ can get away, and so all of this keeps |T|² + |R|² = 1.

const { PI, abs, atan2, cos, exp, hypot, max, sin, sqrt } = Math;

// --- complex numbers, as [re, im] ---------------------------------------------------------------------------------------------------------
const add = (a, b) => [a[0] + b[0], a[1] + b[1]];
const sub = (a, b) => [a[0] - b[0], a[1] - b[1]];
const mul = (a, b) => [a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]];
const by = (a, k) => [a[0] * k, a[1] * k];
const over = (a, b) => {
  const s = b[0] * b[0] + b[1] * b[1];
  return [(a[0] * b[0] + a[1] * b[1]) / s, (a[1] * b[0] - a[0] * b[1]) / s];
};
const inv = (b) => over([1, 0], b);
const cexp = (a) => {
  const e = exp(a[0]);
  return [e * cos(a[1]), e * sin(a[1])];
};
/** The root with a positive real part. */
const root = ([x, y]) => {
  const r = hypot(x, y);
  const u = sqrt(max((r + x) / 2, 0));
  const v = sqrt(max((r - x) / 2, 0));
  return [u, y < 0 ? -v : v];
};
/** ∫₀ᵃ e^{sy + shift} dy. */
const stretch = (s, a, shift = [0, 0]) => {
  if (hypot(...s) * a < 1e-5) return mul(cexp(shift), [a + (s[0] * a * a) / 2, (s[1] * a * a) / 2]);
  return over(sub(cexp(add(by(s, a), shift)), cexp(shift)), s);
};

/** Points and weights of Gauss and Legendre on 0 … 1. */
export function gauss(n) {
  const out = [];
  for (let i = 0; i < n; i++) {
    let x = cos((PI * (i + 0.75)) / (n + 0.5));
    let slope = 1;
    for (let k = 0; k < 60; k++) {
      let [a, b] = [1, x];
      for (let j = 2; j <= n; j++) [a, b] = [b, ((2 * j - 1) * x * b - (j - 1) * a) / j];
      slope = (n * (x * b - a)) / (x * x - 1);
      const dx = b / slope;
      x -= dx;
      if (abs(dx) < 1e-15) break;
    }
    out.push([(1 - x) / 2, 1 / ((1 - x * x) * slope * slope)]);
  }
  return out;
}
const SHELLS = gauss(24); // of the loop's momentum, from none to any. With 16 of these the forms are good to 5 digits or more, and mostly to 9
const FEW = gauss(16);
const TURNS = gauss(8); // of its direction
const LONG = gauss(48);
const FAR = 1.5;
/** A share of the way, 0 … 1, as a momentum from 0 to infinity. */
export const momentumAt = (x) => (FAR * x) / max(1 - x, 1e-12);
/** Where the shells stand, as shares of the way. */
export const steps = SHELLS.map(([x]) => x).sort((x, y) => x - y);
const outward = (list, scale = FAR) => list.map(([x, w]) => [(scale * x) / (1 - x), (w * scale) / (1 - x) ** 2]);

/** The largest momentum at which φ has too little energy to let a Φ go for good. */
export const threshold = (M) => sqrt((1 + M) ** 2 - 1);

// --- integrals over two places --------------------------------------------------------------------------------------------------------------
// A wave on z > 0 is a sum of pieces { out, c, k, shift }: c e^{−kx + shift}, at x = z − a beyond the wall (`out`) or at x = a − z between the walls.
/** ∬ h(z) h'(z') [e^{−α|z−z'|} + sign·e^{−α(z+z')}] over z, z' > 0. */
function pair(h, g, alpha, sign, a) {
  let sum = [0, 0];
  const back = cexp(by(alpha, -2 * a));
  for (const p of h) {
    for (const q of g) {
      let v;
      if (p.out && q.out) {
        const [u, w] = [inv(add(p.k, alpha)), inv(add(q.k, alpha))];
        v = add(over(add(u, w), add(p.k, q.k)), by(mul(mul(u, w), back), sign));
        v = mul(v, cexp(add(p.shift, q.shift)));
      } else if (p.out !== q.out) {
        const [o, i] = p.out ? [p, q] : [q, p];
        const near = stretch([-i.k[0] - alpha[0], -i.k[1] - alpha[1]], a, i.shift);
        const far = stretch(sub(alpha, i.k), a, add(i.shift, by(alpha, -2 * a)));
        v = mul(over(add(near, by(far, sign)), add(o.k, alpha)), cexp(o.shift));
      } else {
        const both = add(p.shift, q.shift);
        const same = stretch(by(add(p.k, q.k), -1), a, both);
        const left = stretch(by(add(p.k, alpha), -1), a, both);
        const right = stretch(sub(alpha, p.k), a, sub(both, by(add(q.k, alpha), a)));
        v = add(over(sub(same, left), sub(alpha, q.k)), over(sub(same, right), add(q.k, alpha)));
        const half = by(alpha, -a);
        v = add(v, by(mul(stretch(sub(alpha, p.k), a, add(p.shift, half)), stretch(sub(alpha, q.k), a, add(q.shift, half))), sign));
      }
      sum = add(sum, mul(mul(p.c, q.c), v));
    }
  }
  return sum;
}
/** cos(pz) and sin(pz) beyond the wall, and whichever fits between the walls, as pieces e^{∓ipx}. */
function plain(p, a, odd) {
  const [c, s] = [cos(p * a), sin(p * a)];
  const cosine = (out) => [[[c / 2, s / 2], [0, out ? -p : p]], [[c / 2, -s / 2], [0, out ? p : -p]]]; // e^{±ip(a ± x)} / 2
  const sine = (out) => cosine(out).map(([[x, y], k], i) => [i ? [-y, x] : [y, -x], k]); // over ±i
  const make = (list, out) => list.map(([v, k]) => ({ out, c: v, k, shift: [0, 0] }));
  const far = [make(cosine(true), true), make(sine(true), true)];
  return a > 0 ? [...far, make((odd ? sine : cosine)(false), false)] : far;
}
/** A wave times e^{−β|z−a|} + s e^{−β(z+a)}. */
const damp = (list, beta, s, a) => list.flatMap(({ out, c, k }) => {
  const once = by(beta, -2 * a);
  return out
    ? [{ out, c, k: add(k, beta), shift: [0, 0] }, { out, c: by(c, s), k: add(k, beta), shift: once }]
    : [{ out, c, k: add(k, beta), shift: [0, 0] }, { out, c: by(c, s), k: sub(k, beta), shift: once }];
});
/** How strongly one wall of two answers a wave of φ that decays with β, the walls' own echoes counted: for waves that are alike at both (s = 1) or opposite (s = −1). */
const answer = (g, beta, s, a) => inv(add([1 / g, 0], over(add([1, 0], by(cexp(by(beta, -2 * a)), s)), by(beta, 2))));

// --- the loops ----------------------------------------------------------------------------------------------------------------------------
const FORMS = [[0, 0], [1, 1], [0, 1], [2, 2], [0, 2], [1, 2]]; // of which two waves each number in a form is
/** What multiplies each number of a form, for a wave whose parts are cos, sin beyond the wall and one part between: v·Q·v. */
const weigh = (v) => FORMS.map(([i, j]) => (v[i] ?? 0) * (v[j] ?? 0) * (i === j ? 1 : 2));

/**
 * The loops round the wall: φ gives off a Φ, meets the wall at least once, and takes it back. As forms, for waves that are alike on both sides and for opposite ones, one
 * for each shell of the loop's momentum if `each` is set, and otherwise summed. `split` is φ's share of the energy, on which nothing depends.
 */
export function round({ p, g, a, M, split = 1 / (1 + M), each = false, shells = SHELLS, turns = TURNS }) {
  const E = hypot(1, p);
  const out = [];
  for (const [K, dK] of outward(shells)) {
    const shell = [new Float64Array(6), new Float64Array(6)];
    for (const [x, w] of turns) {
      const [cs, sn] = [cos((PI / 2) * x), sin((PI / 2) * x)];
      const omega = K * cs; // the rest of K lies along the wall
      const beta = root([1 + K * K - (split * E) ** 2, -2 * split * E * omega]);
      const alpha = root([M * M + K * K - ((1 - split) * E) ** 2, 2 * (1 - split) * E * omega]);
      const weight = (2 * dK * w * (PI / 2) * K * K * sn) / (2 * PI) ** 2; // twice, for both signs of ω
      const deep = mul(by(mul(beta, beta), 4), by(alpha, 2));
      for (const s of a > 0 ? [1, -1] : [1]) {
        const lead = by(over(answer(g, beta, s, a), deep), weight); // ½ of the sum over the two walls, and 2 for z < 0
        for (const odd of [0, 1]) {
          const waves = plain(p, a, odd).map((it) => damp(it, beta, s, a));
          FORMS.forEach(([i, j], n) => {
            if (waves[i] && waves[j]) shell[odd][n] += mul(lead, pair(waves[i], waves[j], alpha, odd ? -s : s, a))[0];
          });
        }
      }
    }
    out.push(shell);
  }
  return each ? out : [0, 1].map((odd) => FORMS.map((_, n) => out.reduce((sum, shell) => sum + shell[odd][n], 0)));
}

/** How much stronger the wall looks to a slow, long wave because of a loop round it, as a share for each µ²: the vertex on the mass shell with no momentum passed on. */
export const stronger = (M) => LONG.reduce((sum, [x, w]) => sum + (w * x) / (x * x + (1 - x) * M * M), 0) / (16 * PI * PI);

/** φ's own cloud on the way from one meeting with the wall to the next, a distance d further on, where it is not a free particle. Mass and size as measured far away. */
export function lines(p, M, d = 0) {
  const E2 = 1 + p * p;
  const [low, high] = [(1 + M) ** 2, (1 - M) ** 2];
  let sum = 0;
  for (const [x, w] of LONG) { // over the mass² s of a φ and a Φ together, s = low + u²
    const u = (2 * x) / (1 - x);
    const s = low + u * u;
    const k = sqrt(s - E2);
    const pairs = (u * sqrt(s - high)) / s / (16 * PI * PI);
    sum += (w * (2 / (1 - x) ** 2) * 2 * u * pairs * exp(-k * d)) / ((s - 1) ** 2 * 2 * k);
  }
  return -sum;
}

/** The wall's own cloud of Φ: the wall changes how many φ come and go beside it, and that gives rise to Φ. A form as in `round`, for u² with Φ of mass M. */
export function cloud({ p, g, a, M }) {
  const forms = [0, 1].map(() => new Float64Array(6));
  const real = (v) => [v, 0];
  for (const odd of [0, 1]) {
    const waves = plain(p, a, odd);
    const squares = FORMS.map(([i, j]) => (waves[i] && waves[j] ? waves[i].flatMap((x) => waves[j].filter((y) => y.out === x.out).map((y) => ({
      out: x.out, c: mul(x.c, y.c), k: add(x.k, y.k), shift: [0, 0],
    }))) : []));
    for (const [K, dK] of outward(LONG)) {
      const beta = sqrt(1 + K * K);
      const weight = (dK * K * K) / (2 * PI * PI);
      const once = real(-2 * beta * a);
      const twice = real(-4 * beta * a);
      const none = [0, 0];
      let source = [];
      for (const s of a > 0 ? [1, -1] : [1]) {
        const lead = -answer(g, real(beta), s, a)[0] / 2 / (4 * beta * beta);
        source = source.concat(
          [{ out: true, c: real(lead), k: real(2 * beta), shift: none }, { out: true, c: real(2 * s * lead), k: real(2 * beta), shift: once }, { out: true, c: real(lead), k: real(2 * beta), shift: twice }],
          a > 0 ? [{ out: false, c: real(lead), k: real(2 * beta), shift: none }, { out: false, c: real(2 * s * lead), k: none, shift: once }, { out: false, c: real(lead), k: real(-2 * beta), shift: twice }] : [],
        );
      }
      const wall = g / (4 * beta ** 3); // put back at the wall, so that a weak wall carries no charge of Φ as a whole
      squares.forEach((list, n) => {
        if (!list.length) return;
        let v = pair(list, source, real(M), 1, a)[0];
        // The source at the wall itself: all of it at z = a, and for one wall both halves meet there.
        for (const it of list) {
          const here = it.out ? add(inv(add(it.k, real(M))), by(inv(add(it.k, real(M))), exp(-2 * M * a))) : add(stretch(sub(real(-M), it.k), a), stretch(sub(real(M), it.k), a, real(-2 * M * a)));
          v += wall * mul(it.c, here)[0];
        }
        forms[odd][n] += (-0.5 / (2 * M)) * 2 * weight * v;
      });
    }
  }
  return forms;
}

// --- put together ---------------------------------------------------------------------------------------------------------------------------
/** The two waves that the wall leaves, each with its phase and its size between the walls. g is the strength of each of the walls at ±a; one wall is two at a = 0. */
export function phases(p, g, a) {
  return [0, 1].map((odd) => {
    if (a === 0 && odd) return { delta: 0, v: [0, 1, 0], at: 0 };
    const [u, slope] = odd ? [sin(p * a), p * cos(p * a)] : [cos(p * a), -p * sin(p * a)];
    const next = (slope + g * u) / p; // the slope beyond the wall over p; at a = 0 half of the wall is on this side
    const size = hypot(u, next);
    // Beyond it is cos(pz + δ), or sin(pz + δ).
    const turn = odd ? atan2(u, next) : atan2(-next, u);
    const delta = turn - p * a;
    return { delta, v: odd ? [sin(delta), cos(delta), 1 / size] : [cos(delta), -sin(delta), 1 / size], at: u / size };
  });
}
export const amplitudes = ([even, odd]) => {
  const [x, y] = [[cos(2 * even), sin(2 * even)], [cos(2 * odd), sin(2 * odd)]];
  return { T: [(x[0] + y[0]) / 2, (x[1] + y[1]) / 2], R: [(x[0] - y[0]) / 2, (x[1] - y[1]) / 2] };
};
const sum = (q, form) => q.reduce((s, v, i) => s + v * form[i], 0);

/** The forms at one momentum, or a stand-in for them between a few momenta. `which` says which loops there are: "wall", "lines" or "all". */
export function forms(setting, which = "wall") {
  return { round: round(setting), cloud: which === "all" ? cloud(setting) : null };
}
/** How much each loop turns the two phases, for each µ²: `[even, odd]` for the wall that only looks stronger, for the wall spread out, for φ's own cloud and the wall's. */
export function turns({ p, g, a, M }, { round: q, cloud: c }, which = "wall") {
  const waves = phases(p, g, a);
  const more = stronger(M);
  return Object.fromEntries(Object.entries({
    stronger: ({ at }) => 2 * g * at * at * more,
    spread: ({ v, at }, odd) => sum(weigh(v), q[odd]) - 2 * g * at * at * more,
    lines: ({ at }, odd) => (which === "wall" ? 0 : g * g * at * at * 2 * (a > 0 ? lines(p, M) + (odd ? -1 : 1) * lines(p, M, 2 * a) : 2 * lines(p, M))),
    cloud: ({ v }, odd) => (c ? sum(weigh(v), c[odd]) : 0),
  }).map(([name, f]) => [name, waves.map((it, odd) => -f(it, odd) / (2 * p))]));
}

/** Forms at any momentum up to `top`, from those at a few: they are smooth, and only the waves have sharp resonances. The further apart the walls, the faster they
 * turn, and the more it takes. */
export function table({ g, a, M, top, low = 0.02 }, which = "wall", n = 10 + Math.ceil(1.4 * a * top) + (which === "all" && M < 0.6 ? 5 : 0)) {
  const at = Array.from({ length: n }, (_, i) => cos((PI * (i + 0.5)) / n));
  // sin(pz) goes with p for a slow particle, and that is taken out first, so that the numbers stay good down to where it hardly moves
  const sines = FORMS.map(([i, j]) => [i, j].filter((k) => k === 1).length);
  const known = at.map((x) => {
    const p = low + ((top - low) * (x + 1)) / 2;
    const { round: q, cloud: c } = forms({ p, g, a, M, shells: FEW }, which);
    const even = (list) => list && list.map((form) => Array.from(form, (v, k) => v / p ** sines[k]));
    return { round: even(q), cloud: even(c) };
  });
  const base = at.map((_, i) => (i % 2 ? -1 : 1) * sin((PI * (i + 0.5)) / n));
  return (p) => {
    const x = (2 * (p - low)) / (top - low) - 1;
    const w = at.map((v, i) => base[i] / (abs(x - v) < 1e-13 ? 1e-13 : x - v));
    const all = w.reduce((s, v) => s + v, 0);
    const mix = (pick) => (pick(known[0]) ? [0, 1].map((odd) => FORMS.map((_, k) => (known.reduce((s, it, i) => s + w[i] * pick(it)[odd][k], 0) / all) * p ** sines[k])) : null);
    return { round: mix((it) => it.round), cloud: mix((it) => it.cloud) };
  };
}

/**
 * How hard the loops round the wall push at each place, for a wave much longer than the cloud, for each shell of the loop's momentum: ∫K(z, z')dz' at each z > 0 of the list.
 * For the picture.
 */
export function halo({ p, g, a, M, split = 1 / (1 + M) }, places, shells = SHELLS, directions = TURNS) {
  const E = hypot(1, p);
  return outward(shells).map(([K, dK]) => {
    const out = new Float64Array(places.length);
    for (const [x, w] of directions) {
      const [cs, sn] = [cos((PI / 2) * x), sin((PI / 2) * x)];
      const beta = root([1 + K * K - (split * E) ** 2, -2 * split * E * K * cs]);
      const alpha = root([M * M + K * K - ((1 - split) * E) ** 2, 2 * (1 - split) * E * K * cs]);
      const lead = by(over(answer(g, beta, 1, a), mul(by(mul(beta, beta), 4), by(alpha, 2))), (2 * dK * w * (PI / 2) * K * K * sn) / (2 * PI) ** 2 / 2);
      const f = (z) => add(cexp(by(beta, -abs(z - a))), cexp(by(beta, -(z + a))));
      const [plus, minus] = [add(beta, alpha), sub(alpha, beta)];
      places.forEach((z, i) => {
        // ∫ over all z' of e^{−α|z−z'|} f(z'): a source of decay β at each wall, seen through a decay α, is 2(α e^{−β r} − β e^{−α r}) / (α² − β²) at a distance r.
        const seen = (r) => {
          const d = mul(plus, minus);
          if (hypot(...d) < 1e-6 * hypot(...alpha) ** 2) return mul(over(add([1, 0], by(alpha, r)), alpha), cexp(by(alpha, -r)));
          return by(over(sub(mul(alpha, cexp(by(beta, -r))), mul(beta, cexp(by(alpha, -r)))), d), 2);
        };
        out[i] += mul(lead, mul(f(z), add(seen(abs(z - a)), seen(z + a))))[0];
      });
    }
    return out;
  });
}
