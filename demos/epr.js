// The argument of Einstein, Podolsky and Rosen as they wrote it in 1935, with position and momentum and not with spins: one pair at a time, in the phase space
// of the particle that nobody has touched. Colour is the phase of its wave function, and there is one only once the other particle has been measured.

import { even, axes } from "./kit/axes.js";
import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, glow, pixels, polyline, signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { BOTH, LEAST, PASS, Pairs } from "./parts/epr.js";

const SEEN = 2; // pairs shown each second at most; of more, one stands for a while
const SOFTLY = 0.06; // of a pair's time, in which II's picture goes over to what is known

const quantum = (p) => p.carry === "state";
const same = (p) => p.check === "same";
const entangled = (p) => p.source === "entangled";
const paced = (p) => ({ ...p, every: Math.max(1, Math.ceil(p.rate / SEEN)) });
/** II's own quantities, its place counted from where the pair's distance x₀ puts it. */
const named = (of) => (of === "x" ? "x₂ − x₀" : "p₂");
const width = (v) => v.toFixed(v < 0.0995 ? 3 : 2);
const spread = (label, more) => range(label, [0.15, 1, 0.05], 0.25, { text: (v) => v.toFixed(2), ...more });

const ARGUMENT = {
  same: "Once the two have parted, ask particle I for its position or for its momentum. For these settings the predicted errors, over separate groups of pairs, multiply to less than 0.5. In the ideal limit of certainty, Einstein, Podolsky and Rosen argued that II must have had both values all along. A wave function cannot say both.",
  other: "One number for II is worked out from I, and the other is measured on II itself. For these settings their expected errors multiply to less than 0.5. They are not simultaneous predictions of both quantities on II: measuring II itself need not preserve its other quantity.",
  independent: "At these spreads the two particles are separable and independent. A reading on I tells nothing about the value on II; their expected prediction-error product is at least 0.5.",
  broad: "The source is entangled, but with these spreads and detector errors the expected prediction-error product is at least 0.5. These settings do not demonstrate the Reid EPR criterion; that does not mean the source has become separable.",
  values: "Here each pair sets out with a position and a momentum for both particles, and a detector only reads them. The white dot is what II carries, and the question put to I does not move it. All results come out as before. This is a theory of the kind that the authors believed in, and for positions and momenta of these pairs it works.",
  classical: "These two start close together, but are not entangled. Position can still tell something of position. Momentum tells nothing, and the expected prediction-error product is at least 0.5.",
};

export default define({
  name: "epr",
  title: "The EPR argument",
  line: "Learn where a particle is, or how fast it goes, from another one far away.",
  thumb: { from: 300, to: 304, seconds: 10, width: 520, params: { rate: 0.4 } },
  shape: "full",
  params: {
    measure: choice("Measure on particle I", [["x", "Position"], ["p", "Momentum"], ["chance", "Either"]], "chance"),
    check: choice("Then measure on particle II", [["same", "The same"], ["other", "The other one"]], "same"),
    carry: choice("What particle II carries", [["state", "A quantum state"], ["values", "Both values from the start"]], "state", { look: true }),
    rate: choice("Pairs each second", [[0.3, "One at a time"], [20, "20"], [1000, "1,000"]], 0.3),
    source: choice("The pairs are", [["entangled", "Entangled"], ["classical", "Only close together"]], "entangled"),
    dx: spread("Spread of the distance, $x_2 - x_1$"),
    dp: spread("Spread of the total momentum, $p_1 + p_2$", { when: entangled }),
    error: range("Error of each reading", [0, 1, 0.05], 0, { advanced: true, text: (v) => v.toFixed(2), note: "The standard error of every detector, in the units of the picture, for position and momentum alike. The square counts the errors on both sides. The cloud, which is II before it is measured, only has that of the reading on I. With the spreads at 0.25, the two predictions together stop beating a wave function at an error of about 0.5." }),
  },
  presets: {
    "Nearly the paper's own state": { source: "entangled", dx: 0.15, dp: 0.15 },
    "Hardly entangled": { source: "entangled", dx: 0.8, dp: 0.8 },
  },
  modes: "measure",
  clock: { unit: "pairs", step: 0.1, pace: (p) => p.rate },
  still: 300.62,
  simulate: (p, more) => {
    const run = new Pairs(paced(p), more);
    run.set = (now, changed) => {
      if (!changed.every((k) => ["measure", "check", "rate"].includes(k))) return false;
      run.ask(paced(now));
      return true;
    };
    return run;
  },
  readings: ({ counted, found, product, sigma, state }) => ({ pairs: counted, x: found.x.left, p: found.p.left, product, sigma, expected: state.product }),
  pictures: {
    stage: canvas(draw, {
      label: "A source sends particle I to the left, where its position or its momentum is measured, and particle II to the right. Both are grey clouds until I is measured, and then II shows its conditional state. Below, position and momentum of particle II: its cloud can narrow in the measured quantity when the reading on I is informative. Beside it, how sharp each prediction is, against the curve below which no wave function can be.",
    }),
    chart: canvas(chart, { label: "Two pictures of the results, a dot for each pair: the position of II against that of I, along a rising line, and the momentum of II against that of I, along a falling line" }),
  },
  words: [
    STORY,
    "The curve on the other picture is the uncertainty relation. Any one wave function for II lies on it or above. What a position on I tells, and what a momentum on I tells, are each on or above it too. The square can lie below the curve for sufficiently sharp correlations. Its position depends on the source and detector errors.",
  ],
  tell: ({ found, product, sigma, state, counted }, p) => ({
    story: (!entangled(p) ? ARGUMENT.classical : p.dx * p.dp === 1 ? ARGUMENT.independent : state.product >= LEAST ? ARGUMENT.broad : !same(p) ? ARGUMENT.other : ARGUMENT.same) + (!quantum(p) ? " " + ARGUMENT.values : ""),
    figure: product && Math.min(found.x.n, found.p.n) > 4
      ? [product.toFixed(3), `± ${sigma.toFixed(3)}, both predictions' errors multiplied. A wave function needs at least 0.5`]
      : ["–", "both predictions' errors multiplied, once there are enough pairs. A wave function needs at least 0.5"],
    key: "Dots: the last pairs that were asked the same on both sides. Lines: what a reading on I tells of II.",
    rows: [
      ["Pairs", count(counted)],
      ...BOTH.map((of) => [
        of === "x" ? "Position of II, off by" : "Momentum of II, off by",
        `${found[of].left === null ? "–" : width(found[of].left)}, expected ${width(state[of].left)}`,
      ]),
      ["Product to expect", state.product.toFixed(3)],
    ],
  }),
  notes: [
    ["The argument, step by step", "First, what is real: if a quantity can be predicted with certainty without disturbing the system in any way, something real corresponds to it. Second, the pairs: from the position of I follows that of II, and from the momentum of I that of II. Third, the two no longer interact, so nothing done to I can change II. Hence both the position and the momentum of II are real. No wave function gives both, so the description by wave functions is not complete. That is all of it. The paper has no spins and no inequality."],
    ["Their objection to themselves", "You can never have both predictions for one pair, because I is measured only once. The authors saw that. If only what is measured counted as real, they answered, then what is real about II would depend on what somebody does to I, far away. “No reasonable definition of reality could be expected to permit this.”"],
    ["What Bohr answered", "In the same year, under the same title: nothing pushes particle II, but the choice made at I decides which predictions about II can be made at all, and so what can be said of it. The words “without in any way disturbing” are not clear, he wrote, and so the conclusion does not follow."],
    ["What Bell added", "Values from the start give all the results here, because the Wigner function of these pairs is nowhere negative and can be read as odds for such values. So this lab cannot decide between the two stories. Other measurements can. With spins, as in the lab “Bell test”, no values from the start give the quantum results, and experiments side with quantum mechanics."],
    ["What is not as in the paper", "The paper's pairs have exactly $x_2 - x_1 = x_0$ and $p_1 + p_2 = 0$. That state cannot be normalised, so here both have a small spread and predictions are nearly certain, not quite. The test with a product of errors is not in the paper either: Margaret Reid gave it in 1989, for laboratories."],
    ["The waves at the top", "For the pure entangled source before a measurement neither particle has a wave function of its own; at the separable endpoint each does. The classical source is a mixture. So each is a grey cloud with some of the waves in it that the pair is a sum of, and each wave has a partner of the same length in the other cloud. With the pure entangled source and perfect detectors, measuring I leaves II with a pure conditional wave function: a spike for a sharp position prediction or a rippling Gaussian for momentum. With noisy readings or a mixed source the picture represents a conditional density matrix instead. Colour is its phase. With “Both values from the start” the two are dots, since there each is somewhere."],
    ["The numbers", "ħ is 1. Results are drawn from the quantum probabilities, and particle II is where the two are when they are measured, with x₀ taken off. The grey cloud is the Wigner function of II, given what is known. The thin lines are two standard errors to each side of what a reading on I tells. The small circle in the corner has the size of the smallest cloud that a wave function can make."],
  ],
});

/** Where the flight goes, and the two squares: [x, y, side]. Side by side, or on a phone one above the other if that leaves them more room. */
function place(w, h, { head, room }) {
  const small = w < 620;
  const gutter = small ? 14 : Math.min(40, 0.035 * w);
  const top = head ? head + (small ? 2 : 6) : 8;
  const flight = Math.min(68, Math.max(40, h * (small ? 0.09 : 0.12)));
  const from = top + flight + 30;
  const space = h - from - 36 - Math.max(room, 4);
  const axis = 38;
  const rows = 62; // between two that stand one above the other
  const gap = axis + (small ? 14 : 34);
  const side = Math.min(space, (w - 2 * gutter - axis - gap) / 2);
  if (small && (space - rows) * 0.46 > side) {
    const wide = w - 2 * gutter - axis;
    const two = Math.min((space - rows) * 0.46, wide);
    const one = Math.min(space - rows - two, wide);
    return { small, gutter, beam: top + flight / 2, flight, state: [(w - one + axis - 10) / 2, from, one], plane: [(w - two + axis - 10) / 2, from + one + rows, two] };
  }
  const left = (w - 2 * side - gap + axis - 6) / 2;
  const y = from + (space - side) / 2;
  return { small, gutter, beam: top + flight / 2, flight, state: [left, y, side], plane: [left + side + gap, y, side] };
}

function draw(c, state) {
  const { frame, params, theme, w, h } = state;
  const at = place(w, h, { head: state.head ?? 0, room: state.room ?? 0 });
  fly(c, state, at);
  phaseSpace(c, state, at);
  plane(c, frame, params, theme, at);
}

/** The source, the two particles and what was read of them. */
function fly(c, state, { gutter, beam: y, flight, small }) {
  const { frame, params, theme, w } = state;
  const { going, standing, pair: { first, second } } = frame;
  const box = small ? 30 : 36;
  const [left, right] = [gutter + box, w - gutter - box];
  const source = left + ((right - left) * PASS.first) / (PASS.first + PASS.second); // I has less far to go, so it is measured first
  const size = { tall: flight / 2 - 3, wide: Math.min(76, 0.17 * (right - left)) };
  polyline(c, [[left, y], [right, y]], theme.line, 1);
  glow(c, source, y, 18, theme);
  c.save();
  c.beginPath();
  c.rect(left, y - flight / 2 - 2, right - left, flight + 4);
  c.clip();
  [["I", left, PASS.first, first], ["II", right, PASS.second, second]].forEach(([name, end, when, read], i) => {
    const s = standing ? 0.55 : Math.min(going / when, 1);
    if (s === 1 || (standing && !i)) return;
    const x = source + (end - source) * s;
    if (quantum(params)) return i && first ? wave(c, frame, theme, x, y, size) : cloud(c, frame, params, theme, x, y, size, Math.min(s * 8, 1));
    disc(c, x, y, 5, theme.strong);
    c.textAlign = "center";
    c.fillStyle = theme.ink;
    c.fillText(name, x, y - 11);
  });
  c.restore();
  [["I", gutter, first], ["II", right, second]].forEach(([name, x, read], i) => {
    c.fillStyle = read ? theme.strong : theme.well;
    c.fillRect(x, y - box / 2, box, box);
    c.strokeStyle = read ? theme.strong : theme.rule;
    c.lineWidth = 1.5;
    c.strokeRect(x, y - box / 2, box, box);
    c.textAlign = "center";
    c.font = `600 ${small ? 14 : 16}px ${SANS}`;
    c.fillStyle = read ? theme.paper : theme.soft;
    c.fillText(read ? read.of : "?", x + box / 2, y + 5);
    c.font = `13px ${SANS}`;
    c.textAlign = i ? "right" : "left";
    c.fillStyle = read ? theme.ink : theme.soft;
    c.fillText(read ? `${i ? named(read.of) : `${read.of}₁`} = ${signed(read.value, 2)}` : `Particle ${name}`, i ? x + box : x, y + box / 2 + 15);
  });
  c.textAlign = "left";
}

const FINE = 1.25; // points between two places of a wave on its way
/** Calls `f(place on the picture, place in the lab's units)` along a stretch of the way, far enough for a cloud to fade out. */
const along = (frame, at, wide, f) => {
  const reach = 2.7 * frame.state.x.true.size;
  for (let d = -1.35 * wide; d <= 1.35 * wide; d += FINE) f(at + d, (d / wide) * reach);
};
/** A grey hill to both sides of the way, `high(x)` tall. */
function hump(c, frame, at, y, wide, high, style) {
  const [above, below] = [[], []];
  along(frame, at, wide, (px, x) => {
    above.push([px, y - high(x)]);
    below.unshift([px, y + high(x)]);
  });
  c.beginPath();
  [...above, ...below].forEach(([px, py], i) => c[i ? "lineTo" : "moveTo"](px, py));
  c.closePath();
  c.fillStyle = style;
  c.fill();
}
/**
 * A particle that has no wave function of its own yet: where it may be, and in it a few of the waves that the pair is a sum of, each of them with its partner in
 * the other particle's cloud, of the same length and going the other way.
 */
function cloud(c, frame, params, theme, at, y, { tall, wide }, alpha) {
  const { x: { true: { size } }, p: { true: { size: rate } } } = frame.state;
  const hill = (x) => Math.exp(-((x / size) ** 2) / 4);
  hump(c, frame, at, y, wide, (x) => tall * hill(x), theme.veil(0.13 * alpha));
  if (!entangled(params)) return;
  for (const p of [0.35, 0.8, 1.4]) {
    const line = [];
    along(frame, at, wide, (px, x) => line.push([px, y - 0.85 * tall * hill(x) * Math.cos(p * rate * x)]));
    polyline(c, line, theme.veil(0.4 * alpha), 1);
  }
}
/**
 * II once I has been measured. The grey hill is where it may be, and the wave in it is ρ(x, x̄), II's density matrix out from its middle: the wave function
 * itself if II has one, and shorter than the hill as far as it has none, such as after a reading with an error.
 */
function wave(c, frame, theme, at, y, { tall, wide }) {
  const { x: [middle, spread], p: [turn, blur] } = known(frame);
  const settled = Math.min((frame.going - PASS.first) / SOFTLY, 1);
  const pure = LEAST / (spread * blur);
  const strength = settled * Math.min(Math.max((pure - 0.1) / 0.5, 0), 1);
  hump(c, frame, at, y, wide, (x) => tall * Math.exp(-(((x - middle) / spread) ** 2) / 4), theme.veil(0.13));
  along(frame, at, wide, (px, x) => {
    const u = x - middle;
    const high = strength * tall * Math.exp(-((u / spread) ** 2) / 8 - ((u * blur) ** 2) / 2);
    const [re, im] = [Math.cos(turn * u), Math.sin(turn * u)];
    if (high * Math.abs(re) < 0.2) return;
    c.fillStyle = css(phaseColour(re, im), theme.light ? 0.8 : 1);
    c.fillRect(px - FINE / 2, re > 0 ? y - high * re : y, FINE + 0.6, high * Math.abs(re)); // a little over the next, so that no seam shows
  });
}

/** What is known of II at this moment: the middle and the spread of its cloud, for x and p. */
function known({ going, state, pair: { first } }) {
  const wide = { x: [0, state.x.true.size], p: [0, state.p.true.size] };
  if (!first) return wide;
  const { of, told } = first;
  const s = Math.min((going - PASS.first) / SOFTLY, 1);
  const ease = s * s * (3 - 2 * s);
  return { ...wide, [of]: [told * ease, wide[of][1] + (state[of].true.known - wide[of][1]) * ease] };
}

function phaseSpace(c, { frame, params, theme, keep, w }, { state: [x0, y0, side], small }) {
  const { state, pair: { first, second, values, off } } = frame;
  const carried = !quantum(params);
  const reach = Math.max(2.4, 2.7 * Math.max(state.x.size, state.p.size));
  const px = (v) => x0 + ((v + reach) / (2 * reach)) * side;
  const py = (v) => y0 + ((reach - v) / (2 * reach)) * side;
  const cloud = known(frame);
  const fine = 128;
  const shade = (of) => Float64Array.from({ length: fine }, (_, i) => Math.exp(-(((((2 * i + 1) / fine - 1) * reach - cloud[of][0]) / cloud[of][1]) ** 2) / 2));
  pixels(c, {
    width: fine, height: fine, at: [x0, y0, side, side], keep: (keep.cloud ??= {}),
    fill: (out) => {
      const [along, across] = [shade("x"), shade("p")];
      const top = carried ? 0.4 : 0.7;
      for (let j = 0, q = 0; j < fine; j++) {
        for (let i = 0; i < fine; i++, q += 4) {
          const s = top * along[i] * across[fine - 1 - j];
          for (let k = 0; k < 3; k++) out[q + k] = Math.round(theme.tone(k, s));
          out[q + 3] = 255;
        }
      }
    },
  });
  const ticks = even(-reach, reach, side < 200 ? 4 : 6);
  axes(c, theme, [x0, y0, side, side], { bottom: { at: px, ticks, name: "position of II, x₂ − x₀" }, left: { at: py, ticks, name: "momentum of II, p₂" } });

  c.save();
  c.beginPath();
  c.rect(x0, y0, side, side);
  c.clip();
  // From where to where II will be found, two standard errors to each side.
  const band = (of, middle, left, dash) => [-2, 2].forEach((k) => {
    const v = middle + k * left;
    polyline(c, of === "x" ? [[px(v), y0], [px(v), y0 + side]] : [[x0, py(v)], [x0 + side, py(v)]], theme.soft, 1, dash);
  });
  if (first) band(first.of, first.told, state[first.of].left, []);
  if (carried && first) {
    // With values of its own, what the other question would have told is as settled, though nobody asked.
    const of = first.of === "x" ? "p" : "x";
    band(of, state[of].slope * (values[of][0] + off[0]), state[of].left, [3, 5]);
  }
  if (second) {
    const line = second.of === "x" ? [[px(second.value), y0], [px(second.value), y0 + side]] : [[x0, py(second.value)], [x0 + side, py(second.value)]];
    polyline(c, line, theme.strong, 2);
  }
  // The least that a wave function fills, for its size: Δx·Δp = 1/2, drawn at one standard deviation.
  const r = (Math.sqrt(LEAST) / (2 * reach)) * side;
  c.beginPath();
  c.arc(x0 + side - r - 8, y0 + side - r - 8, r, 0, 2 * Math.PI);
  c.strokeStyle = theme.soft;
  c.lineWidth = 1;
  c.stroke();
  c.restore();
  if (carried) disc(c, px(values.x[1]), py(values.p[1]), 5, theme.strong, theme.paper, 2);

  c.fillStyle = theme.ink;
  c.textAlign = "left";
  const told = first && `${named(first.of)} will be ${signed(first.told, 2)} ± ${width(state[first.of].left)}`;
  c.fillText(!first ? "Particle II, before I is measured" : second && second.of !== first.of ? `From I: ${first.of}₂. On II: ${second.of}₂` : small || side < 300 ? told : `Known without touching II: ${told}`, x0, y0 - 9);
}

/** Δx against Δp for what can be known of II, with the curve that no wave function can go below. */
function plane(c, { state, found, pair: { first }, product, sigma }, params, theme, { plane: [x0, y0, side] }) {
  const reach = 1.22 * Math.max(state.x.size, state.p.size); // with room for errors
  const px = (v) => x0 + (Math.min(v, reach) / reach) * side;
  const py = (v) => y0 + side - (Math.min(v, reach) / reach) * side;
  const curve = Array.from({ length: 81 }, (_, i) => {
    const v = (LEAST / reach) * ((reach * reach) / LEAST) ** (i / 80);
    return [px(v), py(LEAST / v)];
  });
  c.beginPath();
  c.moveTo(x0, y0 + side);
  c.lineTo(x0, y0);
  for (const [x, y] of curve) c.lineTo(x, y);
  c.lineTo(x0 + side, y0 + side);
  c.closePath();
  c.fillStyle = theme.veil(0.1);
  c.fill();
  polyline(c, curve, theme.ink, 1.5);
  const ticks = even(0, reach, side < 200 ? 3 : 5);
  axes(c, theme, [x0, y0, side, side], { bottom: { at: px, ticks, name: "Δx of II" }, left: { at: py, ticks, name: "Δp of II" } });

  const [{ true: x }, { true: p }] = [state.x, state.p];
  const corner = [px(x.known), py(p.known)];
  const after = { x: [px(x.known), py(p.size)], p: [px(x.size), py(p.known)] };
  const before = [px(x.size), py(p.size)];
  polyline(c, [after.x, corner, after.p], theme.rule, 1, [3, 4]);
  const mark = ([x, y], words, on, [dx, dy], align = "left") => {
    disc(c, x, y, on ? 6 : 4, on ? theme.strong : theme.paper, on ? theme.strong : theme.soft, 1.5);
    c.textAlign = align;
    c.fillStyle = on ? theme.ink : theme.soft;
    c.fillText(words, x + dx, y + dy);
  };
  const short = side < 260;
  const idle = p.known > 0.95 * p.size && x.known < 0.8 * x.size; // the momentum of I tells nothing, so two of the marks are one, and the other two as well
  const crowded = !idle && before[0] - corner[0] < 0.4 * side; // four marks in one place
  const few = crowded || side < 200; // then only what is known now has its name
  const names = idle ? ["", short ? "" : "x₁ known", "p₁ known, or nothing"]
    : ["I not measured", ...(short ? ["x₁ known", "p₁ known"] : ["position of I known", "momentum of I known"])].map((it, i) => (few && i !== (first ? BOTH.indexOf(first.of) + 1 : 0) ? "" : it));
  const edge = x0 + side - 6;
  if (!idle) mark(before, names[0], !first, crowded ? [edge - before[0], -14] : [-9, -9], "right");
  mark(after.x, names[1], first?.of === "x", crowded ? [edge - after.x[0], -14] : [10, 18], crowded ? "right" : "left");
  mark(after.p, names[2], first?.of === "p" || (idle && !first), [edge - after.p[0], idle ? 22 : crowded ? 22 : short ? -14 : -26], "right");
  // The two predictions together, as they turned out.
  const seen = product ? [px(found.x.left), py(found.p.left)] : [px(state.x.left), py(state.p.left)];
  if (product) {
    const [ex, ep] = BOTH.map((of) => found[of].left / Math.sqrt(2 * found[of].n));
    polyline(c, [[px(Math.max(found.x.left - ex, 0)), seen[1]], [px(found.x.left + ex), seen[1]]], theme.strong, 2);
    polyline(c, [[seen[0], py(Math.max(found.p.left - ep, 0))], [seen[0], py(found.p.left + ep)]], theme.strong, 2);
  }
  c.strokeStyle = theme.strong;
  c.lineWidth = 2;
  c.strokeRect(seen[0] - 5, seen[1] - 5, 10, 10);
  c.fillStyle = theme.ink;
  c.textAlign = "left";
  c.textAlign = crowded ? "right" : "left";
  c.fillText(short ? "both" : "both predictions", seen[0] + (crowded ? -11 : 11), seen[1] - 7);
  c.textAlign = "left";
  const head = ["How sharp can II be? Shaded: too sharp for any wave function", "Shaded: too sharp for any wave function", "Shaded: no wave function", "How sharp is II?"];
  c.fillText(head.find((it) => c.measureText(it).width < side + 6) ?? head.at(-1), x0, y0 - 9);
}

function chart(c, { frame: { recent, state }, theme, w, h }) {
  const gap = 34;
  const side = Math.min((w - gap - 34) / 2, h - 32);
  BOTH.forEach((of, i) => {
    const x0 = (w - 2 * side - gap + 24) / 2 + i * (side + gap);
    const y0 = 4;
    const reach = 3 * state[of].size;
    const at = (v) => ((v + reach) / (2 * reach)) * side;
    axes(c, theme, [x0, y0, side, side], {
      bottom: { at: (v) => x0 + at(v), ticks: even(-reach, reach, 3), name: `${of}₁` },
      left: { at: (v) => y0 + side - at(v), ticks: [], name: of === "x" ? "x₂ − x₀" : "p₂" },
    });
    c.save();
    c.beginPath();
    c.rect(x0, y0, side, side);
    c.clip();
    const { slope } = state[of];
    polyline(c, [[x0, y0 + side - at(-reach * slope)], [x0 + side, y0 + side - at(reach * slope)]], theme.soft, 1);
    c.fillStyle = theme.grain;
    for (const [a, b] of recent[of]) c.fillRect(x0 + at(a) - 1, y0 + side - at(b) - 1, 2, 2);
    c.restore();
  });
}
