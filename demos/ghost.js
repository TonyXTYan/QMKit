// Ghost imaging, one simulated pair at a time: an object in one beam with a detector behind it that only clicks, and a camera in the
// other beam. In greys, because nothing here is a phase.

import { STORY, choice, define, range } from "./kit/define.js";
import { NIGHT, count, disc, glow, pixels, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { GHOST, GhostRun } from "./parts/sim.js";

const DRAWN = 6; // pairs drawn each second at most; the rest are only counted
const SHOWN = 0.45; // seconds a drawn pair stays
const { reach } = GHOST;

const STORIES = {
  entangled: {
    position: "Here the two photons of a pair always turn up at almost the same place, so a click behind the object marks its shape on the camera.",
    momentum: "In the far field the same pairs turn up opposite each other, and the image is upside down. It is as sharp as before. Pairs that are sharp both ways like this have to be entangled.",
  },
  classical: {
    position: "These pairs also turn up side by side, but with no entanglement. In this plane they make the very same image, so an image here proves nothing quantum.",
    momentum: "Here the same pairs head off in unrelated directions. The clicks still come, but they say nothing about the camera, and the image is gone.",
  },
  thermal: {
    position: "Photons from a hot source tend to arrive in bunches, so a click makes a photon at the same place a little likelier. The image is there on top of many chance coincidences. Take those away, send plenty of pairs, and it shows. A larger distance between the two places brings it out sooner.",
    momentum: "Thermal light keeps its faint image in the far field too, and the right way up. The chance coincidences stay with it, and that is what sets it apart from entangled pairs.",
  },
};
const setPace = (run, { rate }) => Object.assign(run, { shown: Math.max(1, Math.ceil(rate / DRAWN)) });
const less = (p) => p.show === "less";

export default define({
  name: "ghost",
  title: "Ghost imaging",
  line: "A camera pictures an object that none of its own photons went near.",
  thumb: { from: 200, to: 100000, log: true, hold: 1, width: 560 },
  shape: "tall",
  params: {
    source: choice("Light", [["entangled", "Entangled pairs"], ["classical", "Same-place pairs"], ["thermal", "Thermal light"]], "entangled"),
    plane: choice("Object and camera are in", [["position", "An image of the source"], ["momentum", "The far field"]], "position", { note: "An image of the source shows where each photon was made, and the far field which way it flew. Entangled pairs agree in both, same-place pairs in the first alone." }),
    object: choice("Object", [["F", "F"], ["psi", "ψ"], ["slits", "Two slits"]], "F"),
    show: choice("Show with a click", [["all", "Every photon kept"], ["less", "Less those by chance"]], "all", { look: true, note: "Some clicks come along with a camera photon by chance. Taking away as many as chance would give leaves the ones that carry the image, about 1 in 100 with thermal light." }),
    rate: choice("Pairs each second", [[10, "10"], [1000, "1,000"], [10000, "10,000"], [200000, "200,000"]], 1000),
    delta: range("Distance between a pair's two places", [0.05, 0.5, 0.01], 0.12, { text: (v) => `${v.toFixed(2)} mm`, note: "How far apart the two photons of a pair are made, as a rule. No image can be sharper: with 0.12 mm an edge is blurred over about 0.12 mm." }),
    spread: range("Width of the beam", [0.4, 2, 0.1], GHOST.spread, { advanced: true, text: (v) => `${v.toFixed(1)} mm`, note: "A narrow beam misses the ends of the object." }),
    pixels: choice("Pixels of the camera", [32, 64, 128].map((n) => [n, `${n} × ${n}`]), GHOST.pixels, { advanced: true, whole: true, note: "More pixels show more, but each needs its own photons." }),
    dark: range("False clicks behind the object", [0, 50, 1], 0, { advanced: true, text: (v) => `${Math.round(v)}%`, note: "How often, for each pair, that detector clicks though nothing came through. Such a click keeps a photon that says nothing about the object, so the image pales. Taking away those by chance brings it back." }),
  },
  clock: { unit: "pairs", step: 1, pace: (p) => p.rate },
  still: 100000,
  simulate: (p, more) => {
    const run = new GhostRun({ ...p, dark: p.dark / 100 }, more);
    run.set = (now, changed) => changed.every((k) => k === "rate") && Boolean(setPace(run, now));
    return setPace(run, p);
  },
  readings: ({ sent, clicks, blur, genuine, product }) => ({ sent, clicks, blur, genuine, product }),
  pictures: {
    stage: canvas(draw, {
      label: "Three squares: an object with a detector behind it, a camera's picture of every photon, which is a round blur, and the same camera's picture with only the photons whose partners passed the object, which shows its shape.",
    }),
    chart: canvas(chart, { label: "Kept photons in each column of the camera, with what they tend to as a line" }),
  },
  words: [
    "The photons that meet the object end in a detector that only clicks and cannot tell where. The photons that reach the camera never went near the object. Neither one has a picture. Keep only the camera's photons that came with a click, and the object appears.",
    STORY,
  ],
  tell: ({ sent, clicks, blur, genuine, product }, p) => ({
    story: STORIES[p.source][p.plane],
    figure: [count(clicks), `clicks from ${count(sent)} pairs`],
    key: less(p)
      ? "Bars: kept photons in each column of the camera, less those expected by chance. Line: what they tend to."
      : "Bars: kept photons in each column of the camera. Line: what they tend to. Dashed: what chance alone would give.",
    rows: [
      ["Blur of the image", blur ? `${blur.toFixed(2)} mm` : "no image"],
      ["Kept photons that carry the image", `${(100 * genuine).toFixed(genuine > 0 && genuine < 0.1 ? 1 : 0)}%`],
      ["$\\Delta(x_1 - x_2) \\cdot \\Delta(k_1 + k_2)$", product.toFixed(2)],
      ["These pairs are", product < 0.995 ? "below 1, so entangled" : product < 1.005 ? "at the limit of 1" : "above 1"],
    ],
  }),
  leavesOut: "Beams are Gaussian, nothing is lost on the way, and the detectors are ideal but for the false clicks that you set. What a real crystal does to the shape of its beams is not here.",
  notes: [
    ["The pairs", "Textbook models with Gaussian beams, 1 mm wide at the source unless you change it, and ideal detectors. Each pair is drawn from the model's joint probability, and the first photon then passes the object or does not. Real pairs from a crystal are close to the entangled model, not equal to it."],
    ["Less those by chance", "Chance would keep the camera's own count times the share of pairs that click. The sum is over the same pairs, so more than chance in one place means a little less than chance in others."],
    ["The far field", "A lens turns each photon's direction into a place. The lens is chosen so that the picture from entangled pairs keeps its size, whatever the distance between a pair's two places. The object and its size are the same in both planes."],
    ["The test of entanglement", "Δ is a standard deviation along one direction, over all pairs, before the object. For pairs that are not entangled the product of the two is never below 1. Same-place pairs are two separate packets round one random centre, the best that such pairs can do."],
  ],
});

/** A picture of the camera with a pixel for each of its own, scaled to its brightest ones. Counts are light, whatever the theme. */
const exposure = (picture) => (out) => {
  const top = Math.max(Float64Array.from(picture).sort()[Math.floor(0.997 * picture.length)], 1);
  const side = Math.sqrt(picture.length);
  for (let i = 0; i < side; i++) {
    for (let j = 0; j < side; j++) {
      const v = Math.min(Math.max(picture[i * side + j] / top, 0), 1);
      const q = 4 * ((side - 1 - j) * side + i);
      out[q] = out[q + 1] = out[q + 2] = Math.round(255 * v ** 0.8);
      out[q + 3] = 255;
    }
  }
};
/** Where the three squares go, each as [left, top, side]. */
function place(w, h, room) {
  const small = w < 620 && h > 0.8 * w;
  const gutter = w < 620 ? 16 : Math.min(48, 0.04 * w);
  const space = h - 20 - room; // above the buttons
  if (small) {
    const gap = 14;
    const lower = Math.min(space * 0.56 - 26, w - 2 * gutter);
    const upper = Math.min(space * 0.44 - 26, (w - 2 * gutter - gap) / 2);
    const middle = (w - gap) / 2;
    return { small, object: [middle - upper, 28, upper], every: [middle + gap, 28, upper], kept: [(w - lower) / 2, 28 + upper + 30, lower] };
  }
  const side = Math.min(space - 44, (w - 2 * gutter) / 3.35);
  const spare = w - 2 * gutter - 3 * side;
  const top = 32 + (space - 44 - side) / 2;
  const gap = Math.min(spare * 0.3, 40);
  const between = Math.min(spare - gap, side * 0.6);
  const left = (w - 3 * side - gap - between) / 2;
  return { small, object: [left, top, side], every: [left + side + between, top, side], kept: [left + 2 * side + between + gap, top, side] };
}

function draw(c, { frame, params, t, theme, w, h, keep, still, room }) {
  const { every, kept, object, latest, clicked, clicks, sent } = frame;
  const { rate } = params;
  const at = place(w, h, room);
  const inside = ([x0, y0, side], [x, y]) => [x0 + ((x + reach) / (2 * reach)) * side, y0 + ((reach - y) / (2 * reach)) * side];
  const age = (n) => (still ? Infinity : (t - n) / rate);

  // The source stands between the object and the camera, where there is room to show it.
  if (!at.small) {
    const y = at.object[1] + at.object[2] / 2;
    const [from, to] = [at.object[0] + at.object[2], at.every[0]];
    polyline(c, [[from, y], [to, y]], theme.line, 1);
    glow(c, (from + to) / 2, y, Math.min(22, (to - from) / 2), theme);
  }
  // The object is a plate with openings. Behind it, one detector takes whatever comes through.
  const [ox, oy, side] = at.object;
  c.fillStyle = theme.plate;
  c.fillRect(ox, oy, side, side);
  c.fillStyle = theme.opening;
  for (const [x0, x1, y0, y1] of object) {
    const [a, b] = [inside(at.object, [x0, y1]), inside(at.object, [x1, y0])];
    c.fillRect(a[0] - 0.25, a[1] - 0.25, b[0] - a[0] + 0.5, b[1] - a[1] + 0.5); // touching openings leave no seam
  }
  const share = clicks / Math.max(sent, 1);
  const shown = less(params) ? kept.map((v, i) => v - share * every[i]) : kept;
  [["every", every], ["kept", shown]].forEach(([name, picture]) => {
    const [x, y, size] = at[name];
    const fine = Math.sqrt(picture.length);
    pixels(c, { width: fine, height: fine, at: [x, y, size, size], smooth: false, keep: (keep[name] ??= {}), fill: exposure(picture) });
    polyline(c, [[x, y], [x + size, y], [x + size, y + size], [x, y + size], [x, y]], theme.line, 1);
  });
  if (latest && age(latest.n) < SHOWN) {
    const mark = (box, spot, bright) => {
      const [x, y] = inside(box, spot);
      if (x < box[0] || x > box[0] + box[2] || y < box[1] || y > box[1] + box[2]) return;
      disc(c, x, y, 5, null, NIGHT.black, 5);
      disc(c, x, y, 5, null, bright ? NIGHT.white : NIGHT.grey, 2);
    };
    mark(at.object, latest.first, latest.click);
    mark(at.every, latest.second, latest.click);
    if (latest.click) mark(at.kept, latest.second, true);
  }
  c.fillStyle = theme.ink;
  const names = side < 250 ? ["The object", "Camera, every photon", "Camera, with a click"] : ["The object, and a detector behind it", "The camera, every photon", "The camera, with a click"];
  [at.object, at.every, at.kept].forEach(([x, y, size], i) => {
    c.fillStyle = theme.ink;
    c.fillText(i === 2 && less(params) ? `${names[i]}, less chance` : names[i], x, y - 9);
    if (i === 0) disc(c, x + size - 6, y - 13, 5, age(clicked) < 0.12 ? theme.strong : theme.line); // the lamp lights with each click
  });
}

function chart(c, { frame: { counted, expected, all, clicks, sent, byChance }, params, theme, w, h }) {
  const net = less(params);
  const chance = all.map((v) => (v * clicks) / Math.max(sent, 1));
  const bars = net ? counted.map((v, i) => v - chance[i]) : counted;
  const line = net ? expected.map((v, i) => v - byChance[i] * sent) : expected;
  const top = Math.max(...bars, ...line, 1) * 1.06;
  const low = Math.min(0, net ? Math.max(Math.min(...bars, ...line), -top) : 0);
  const y = (v) => h - 2 - ((Math.max(v, low) - low) / (top - low)) * (h - 6);
  const step = w / counted.length;
  c.fillStyle = theme.bar;
  bars.forEach((v, i) => c.fillRect(i * step + 0.5, Math.min(y(v), y(0)), step - 1, Math.abs(y(v) - y(0))));
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  if (!net) polyline(c, Array.from(byChance, (v, i) => [(i + 0.5) * step, y(v * sent)]), theme.soft, 1.5, [4, 4]);
  polyline(c, Array.from(line, (v, i) => [(i + 0.5) * step, y(v)]), theme.strong, 2);
}
