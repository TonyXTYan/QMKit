// Grover's search over a floor of places: every place is a column as high as its amplitude and coloured by its phase, and beside them
// the same state as an arrow that two mirrors turn. The state between two steps is a real one too, so nothing here is filled in.

import { qm } from "./kit/qm.js";
import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, percent, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";

const SHOWN = 2.2; // seconds that the result of a look stays up
const whole = (v, least) => Math.max(least, Math.round(v));
const searchOf = (p) => {
  const items = whole(p.items, 16);
  const search = qm.grover.search({ items, marked: Math.min(whole(p.marked, 1), items) });
  return (p.turn ?? 180) === 180 ? search : new Turned(search, (p.turn * Math.PI) / 180);
};
/**
 * Steps that turn both phases by `phi` and not by half a turn: of the right answers, and then of all that differs from the even start, the
 * other way round. Such a step goes less far, and at the angle where a whole number of them fits exactly the search never misses.
 */
export class Turned {
  constructor(search, phi) {
    const { items, marked, angle } = search;
    Object.assign(this, { search, phi, items, marked, angle, states: [[[Math.cos(angle), 0], [Math.sin(angle), 0]]] });
    const each = 2 * Math.asin(Math.sin(2 * angle) * Math.sin(phi / 2)); // about how far the arrow gets in a step, or a little more
    const hump = Math.ceil(Math.PI / Math.max(each, 1e-3)) + 1;
    this.best = 0;
    for (let k = 1; k <= hump; k++) if (this.success(k) > this.success(this.best) + 1e-9) this.best = k;
  }
  #turned([rest, marked], first, second) {
    const spin = ([x, y], a) => [x * Math.cos(a) - y * Math.sin(a), x * Math.sin(a) + y * Math.cos(a)];
    const [c, s] = [Math.cos(this.angle), Math.sin(this.angle)];
    const m = spin(marked, first);
    if (!second) return [rest, m];
    const even = [0, 1].map((i) => c * rest[i] + s * m[i]);
    const go = (v, on) => {
      const off = spin([v[0] - on * even[0], v[1] - on * even[1]], -second);
      return [on * even[0] + off[0], on * even[1] + off[1]];
    };
    return [go(rest, c), go(m, s)];
  }
  /** As the library's search gives them: the amplitude of each right place and of each wrong one, after any number of steps. */
  amplitudes(steps) {
    const { states, phi, items, marked: M } = this;
    const done = Math.floor(steps);
    const part = steps - done;
    while (states.length <= done) states.push(this.#turned(states.at(-1), phi, phi));
    const [rest, marked] = part > 0 ? this.#turned(states[done], phi * Math.min(2 * part, 1), phi * Math.max(2 * part - 1, 0)) : states[done];
    const each = ([re, im], n) => (n ? { re: re / Math.sqrt(n), im: im / Math.sqrt(n) } : { re: 0, im: 0 });
    return { marked: each(marked, M), rest: each(rest, items - M) };
  }
  success(steps) {
    const { re, im } = this.amplitudes(steps).marked;
    return this.marked * (re * re + im * im);
  }
  classical(looks) {
    return this.search.classical(looks);
  }
}
/**
 * What a look finds after `steps`, if each step has the chance `slip` of leaving the register in a random mixture of all its places. The
 * steps after that change nothing about such a mixture, so only the runs without a slip still turn. `best` is the whole step to look at.
 */
function slipping(search, slip) {
  const guess = search.marked / search.items;
  const success = (steps) => {
    const clean = (1 - slip) ** steps;
    return clean * search.success(steps) + (1 - clean) * guess;
  };
  let { best } = search;
  if (slip > 0) while (best > 0 && success(best - 1) >= success(best)) best--;
  return { success, best };
}
const paceOf = (search) => Math.min(Math.max(search.best / 9, 0.55), 3);

export class Hunt {
  t = 0;
  start = 0; // when the present search began
  found = null;
  looks = 0;
  hits = 0;
  constructor({ slip = 0, ...params }, { random = Math.random } = {}) {
    this.random = random;
    this.search = searchOf(params);
    this.real = slipping(this.search, slip / 100);
    const { items, marked } = this.search;
    const places = new Set();
    // The first right answer stands in the open, away from the edges, so that it is easy to follow.
    const side = Math.ceil(Math.sqrt(items));
    const inner = () => Math.floor(side * (0.25 + 0.5 * random()));
    places.add(Math.min(inner() * side + inner(), items - 1));
    while (places.size < marked) places.add(Math.min(Math.floor(random() * items), items - 1));
    this.places = [...places].sort((a, b) => a - b);
  }
  advance(by) {
    this.t += by;
    if (this.found && this.t >= this.start) this.found = null;
  }
  get steps() {
    return Math.max(this.t - this.start, 0);
  }
  /** Opens one place, drawn with the chances of this moment. The state is gone after that, so a new search follows. */
  look() {
    if (this.found) return;
    const { search, places, real } = this;
    const chance = real.success(this.steps);
    const hit = this.random() < chance || places.length === search.items;
    let place;
    if (hit) place = places[Math.floor(this.random() * places.length)];
    else {
      place = Math.floor(this.random() * (search.items - places.length));
      for (const p of places) if (place >= p) place++;
    }
    this.looks++;
    this.hits += hit ? 1 : 0;
    this.found = { place, hit, steps: this.steps, chance };
    this.start = this.t + SHOWN * paceOf(search);
  }
  frame() {
    const { search, real, places, steps, found, looks, hits } = this;
    const { items, angle } = search;
    const { best } = real;
    const a = search.amplitudes(steps);
    // Where the arrow stood after each whole step, by the sizes of its two parts: with other turns than half ones they also differ in phase.
    const stood = search instanceof Turned ? Array.from({ length: Math.min(Math.floor(steps + 1e-9), 40) + 1 }, (_, i) => Math.asin(Math.min(Math.sqrt(search.success(Math.floor(steps + 1e-9) - i)), 1))) : null;
    return {
      steps, items, places, angle, stood, best, looks, hits, found: found && { ...found },
      marked: [a.marked.re, a.marked.im], rest: [a.rest.re, a.rest.im],
      success: real.success(steps), top: real.success(best), next: real.success(best + 1),
    };
  }
}

export default define({
  name: "grover",
  title: "Grover's search",
  line: "A quantum computer finds one place out of a thousand in 25 steps.",
  thumb: { from: 0, to: 24, seconds: 8, width: 520 },
  params: {
    items: choice("Places to search", [[16, "16"], [64, "64"], [256, "256"], [1024, "1,024"]], 256),
    marked: range("Right answers among them", [1, 8, 1], 1),
    slip: range("Steps that go wrong", [0, 20, 0.1], 0, {
      advanced: true, exact: true, unit: "%", text: (v) => `${+v.toFixed(2)}%`, note: "Such a step leaves the register in any of its places at random. The columns and the arrow show a run without one.",
    }),
    turn: range("Each half of a step turns a phase by", [60, 180, 0.1], 180, {
      advanced: true, exact: true, unit: "°", text: (v) => `${+v.toFixed(1)}°`, note: "Grover's own step turns signs, which is 180°. A smaller turn goes less far in a step, so that a whole number of them can end exactly at the right answer.",
    }),
  },
  presets: { "One step is enough": { items: 16, marked: 4 }, "A long search": { items: 1024, marked: 1 }, "Never miss": { items: 16, marked: 1, turn: 125.7 } },
  clock: { unit: "steps", step: 1, pace: (p) => paceOf(searchOf(p)) },
  still: (p) => Math.max(1, Math.round(0.62 * searchOf(p).best)),
  simulate: (p, more) => new Hunt(p, more),
  readings: ({ steps, success, best, top, looks, hits }) => ({ steps, success, best, top, looks, hits }),
  buttons: [{ label: "Look now", act: "look", off: ({ found }) => Boolean(found) }],
  pictures: {
    stage: canvas(draw, {
      label: "A floor with a column for every place, as high as its amplitude. The columns start level, and the one at the right answer grows. Beside it, the same state as an arrow on a circle that turns towards the right answers.",
    }),
    chart: canvas(chart, { label: "The chance of finding a right answer against the number of steps, which rises, falls and rises again" }),
  },
  words: [
    "One place out of many holds the right answer, and there is nothing to go by. The register starts in every place at once, all with the same amplitude. A step first turns over the sign of the right answer, then reflects every amplitude about their mean.",
    STORY,
  ],
  tell: ({ steps, items, places, best, success, top, looks, hits, found }, { slip }) => {
    const M = places.length;
    const after = steps / Math.max(best, 1);
    const steady = `${count(best)} step${best === 1 ? "" : "s"}`;
    return {
      story: found
        ? found.hit
          ? "Found it. Looking leaves the register in the one place that was opened, so the next search starts from the beginning."
          : "Wrong place. A look opens only one, and it ends the search, so the next one starts from the beginning."
        : best === 0
          ? "So many of the places are right that a step cannot help. Just look."
          : after < 0.75
            ? `Each step moves a little amplitude from all the wrong places to ${M === 1 ? "the right one" : "the right ones"}. ${success < 0.5 ? "Look now and you will most likely find a wrong one." : `A look now would more likely than not find ${M === 1 ? "it" : "one"}, and at the best time it is likelier still.`}`
            : after < 1.2
              ? slip > 0 && top < 0.9
                ? "Now is the time to look, although steps that went wrong have already spoiled some of the runs. Going on would lose more to them than it gains."
                : `Now is the time to look. ${success > 0.95 ? "Nearly all the amplitude stands" : "As much of the amplitude as there will be stands"} at the right ${M === 1 ? "answer" : "answers"}.`
              : after < 2
                ? "Too long. The state has turned past the right answer, and every further step takes amplitude away from it."
                : "It goes round and round. Without knowing how many answers are right, you would not know when to stop.",
      figure: [percent(success), `chance that a look now finds ${M === 1 ? "it" : "one"}`],
      key: "That chance against the number of steps. Dashed: opening as many places one by one.",
      rows: [
        ["Steps so far", steps.toFixed(1)],
        ["Best time to look", `after ${steady}, at ${percent(top)}`],
        ["Opening places one by one", `${((items + 1) / (M + 1)).toFixed(1)} on average`],
        ["Your looks", looks ? `${count(hits)} of ${count(looks)} found ${M === 1 ? "it" : "one"}` : "none yet"],
      ],
    };
  },
  leavesOut: "Errors, but for the steps that go wrong if you set them. So is the work of marking the right answers: for a real question that takes gates of its own, often more than all the rest.",
  notes: [
    ["The model", "An ideal quantum computer, worked out here on an ordinary one. Grover's method (Physical Review Letters 79, 325, 1997) takes some $(\\pi/4)\\sqrt{N}$ steps for one right place among $N$, and $(\\pi/4)\\sqrt{N/M}$ for $M$ of them. No quantum method can do it in far fewer."],
    ["Between the steps", "Colour is the phase of an amplitude. In the first half of a step the phase of the right answers turns, and in the second half so does everything that differs from the even start, by half a turn each unless the advanced settings say otherwise. Each moment on the way is a state that the machine could really be in, and the chart follows it: turning a phase changes no chance, so the curve rests in the first half and moves in the second."],
    ["Never missing", "With half turns the arrow seldom stops exactly on the right answer. Turned less, by an angle that depends on $N$ and $M$, it does after a whole number of steps, one more than Grover's at most. For one place of 16 that is 125.7° and 3 steps (Long, Physical Review A 64, 022307, 2001)."],
    ["The arrow", "All the right places together make one direction and all the wrong ones the other, so the state is an arrow in a plane. Two mirrors make a turn: each step takes the arrow round by twice the angle it started at. While a mirror is at work the arrow is seen turning about it, from the side."],
  ],
});

// --- the pictures ---------------------------------------------------------------------------------------------------------------------
/** The three faces of a column that anyone sees, darker away from the light. */
const FACES = (light) => (light ? [0.92, 0.6, 0.36] : [1, 0.42, 0.2]);

function draw(c, state) {
  const { frame, w, h, theme, room } = state;
  const { found, best, steps } = frame;
  const small = w < 620;
  const stacked = w < 1.15 * (h - room);
  const gutter = small ? 14 : Math.min(48, 0.04 * w);
  const bottom = h - room - 12;
  const dial = stacked ? Math.min(0.17 * bottom, 0.2 * w) : Math.min(0.17 * w, 0.33 * bottom);
  const floor = stacked
    ? { x: gutter, y: 2 * dial + 62, w: w - 2 * gutter, h: bottom - 2 * dial - 62 }
    : { x: gutter, y: 26, w: w - 3 * gutter - 2 * dial - 70, h: bottom - 26 };
  field(c, state, floor);
  const at = stacked ? [w - gutter - dial - 34, dial + 34] : [w - gutter - dial - 34, 0.5 * bottom + 8];
  turning(c, state, at, dial);

  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  c.font = `600 ${small ? 17 : 20}px ${SANS}`;
  const done = found ? Math.floor(found.steps) : Math.floor(steps + 1e-9);
  c.fillText(found ? (found.hit ? "Found" : "Not here") : `${count(done)} step${done === 1 ? "" : "s"}`, gutter, 30);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  const part = steps - Math.floor(steps + 1e-9);
  const say = found
    ? [`after ${found.steps.toFixed(1)} steps,`, `at a chance of ${percent(found.chance)}`]
    : part < 1e-6 || best === 0 ? ["best to look", `after ${best}`] : part < 0.5 ? [frame.stood ? "turning the phase" : "turning the sign", "of the right answer"] : frame.stood ? ["turning all but", "the mean"] : ["reflecting", "about the mean"];
  say.forEach((line, i) => c.fillText(line, gutter, 50 + 17 * i));
}

function field(c, { theme, frame }, box) {
  const { items, places, marked, rest, found } = frame;
  const side = Math.ceil(Math.sqrt(items));
  const half = Math.min(box.w / 2, box.h * 0.62); // from the middle of the floor to its left and right corners
  const deep = 0.42 * half;
  const tall = box.h - 2 * deep;
  const [cx, top] = [box.x + box.w / 2, box.y + tall]; // the far corner of the floor
  const [a, b] = [half / side, deep / side];
  const at = (i, j, up = 0) => [cx + (i - j) * a, top + (i + j) * b - up];
  const face = (points) => points.forEach(([x, y], i) => c[i ? "lineTo" : "moveTo"](x, y));

  c.beginPath();
  face([at(0, 0), at(side, 0), at(side, side), at(0, side)]);
  c.closePath();
  c.fillStyle = theme.well;
  c.fill();
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.stroke();

  const right = new Set(places);
  const m = side > 24 ? 0.06 : 0.09; // the gap round a column
  const height = (z) => (z[0] ** 2 + z[1] ** 2) ** 0.5 * tall;
  // Brightness is the size of the amplitude, against the most that a right answer can have.
  const paints = (z, plain = false) => FACES(theme.light).map((g) => {
    if (plain) return theme.veil(g);
    const bright = 0.16 + 0.84 * Math.min(Math.hypot(...z) * Math.sqrt(places.length), 1) ** 0.8;
    return css(phaseColour(z[0], z[1]).map((v, k) => theme.ground[k] - (theme.ground[k] - v * g) * (theme.light ? 0.35 + 0.65 * bright : bright)));
  });
  // Columns on one diagonal never hide each other, so each diagonal goes in one go, from the back to the front.
  const columns = (cells, up, [lid, left, near]) => {
    if (!cells.length || up < 0.3) return;
    const faces = [
      [left, (i, j) => [at(i + m, j + 1 - m), at(i + 1 - m, j + 1 - m), at(i + 1 - m, j + 1 - m, up), at(i + m, j + 1 - m, up)]],
      [near, (i, j) => [at(i + 1 - m, j + m), at(i + 1 - m, j + 1 - m), at(i + 1 - m, j + 1 - m, up), at(i + 1 - m, j + m, up)]],
      [lid, (i, j) => [at(i + m, j + m, up), at(i + 1 - m, j + m, up), at(i + 1 - m, j + 1 - m, up), at(i + m, j + 1 - m, up)]],
    ];
    for (const [paint, corners] of faces) {
      c.beginPath();
      for (const [i, j] of cells) {
        face(corners(i, j));
        c.closePath();
      }
      c.fillStyle = paint;
      c.fill();
    }
  };
  const most = tall / Math.sqrt(places.length); // as high as a right answer can get
  const colours = [paints(rest), paints(found ? [1 / Math.sqrt(places.length), 0] : marked), paints([1, 0], true)];
  for (let d = 0; d <= 2 * (side - 1); d++) {
    const cells = [[], []];
    for (let i = Math.max(0, d - side + 1); i <= Math.min(d, side - 1); i++) {
      const place = i * side + d - i;
      if (place < items) cells[right.has(place) ? 1 : 0].push([i, d - i, place]);
    }
    if (found) {
      const here = cells.flat().filter(([, , place]) => place === found.place);
      for (const [i, j] of cells[1]) polyline(c, [at(i + 0.5, j + 0.5), at(i + 0.5, j + 0.5, most)], theme.rule, 1, [3, 4]);
      columns(here, tall, found.hit ? colours[1] : colours[2]);
      continue;
    }
    columns(cells[0], height(rest), colours[0]);
    for (const [i, j] of cells[1]) polyline(c, [at(i + 0.5, j + 0.5, height(marked)), at(i + 0.5, j + 0.5, most)], theme.soft, 1, [3, 4]);
    columns(cells[1], height(marked), colours[1]);
  }
}

/** The arrow of the whole state, between "all wrong" across and "all right" up. */
function turning(c, { theme, frame }, [x, y], r) {
  const { items, places, marked, rest, found, angle, steps, stood } = frame;
  const M = places.length;
  const put = (u, v) => [x + u * r, y - v * r];
  disc(c, x, y, r, null, theme.rule, 1);
  polyline(c, [put(-1, 0), put(1, 0)], theme.line, 1);
  polyline(c, [put(0, -1), put(0, 1)], theme.line, 1);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textBaseline = "middle";
  c.textAlign = "center";
  c.fillText("right", x, y - r - 12);
  c.textAlign = "left";
  c.fillText("wrong", x + r + 6, y);
  if (found) {
    const to = found.hit ? [0, 1] : [1, 0];
    polyline(c, [[x, y], put(...to)], theme.strong, 3);
    disc(c, ...put(...to), 6, theme.strong);
    return;
  }
  const done = Math.floor(steps + 1e-9);
  const part = steps - done;
  // Where it stood after each whole step.
  for (let k = Math.max(0, done - 40); k <= done; k++) {
    const a = stood ? stood[done - k] : (2 * k + 1) * angle;
    polyline(c, [[x, y], put(Math.cos(a), Math.sin(a))], theme.veil(0.12 + 0.2 * (1 - (done - k) / 41) ** 3), 1.5);
  }
  if (part > 1e-6 && !stood) {
    const mirror = part < 0.5 ? 0 : angle;
    const [u, v] = [Math.cos(mirror) * 1.08, Math.sin(mirror) * 1.08];
    polyline(c, [put(-u, -v), put(u, v)], theme.soft, 1.5, [6, 5]);
  }
  const size = (z) => (stood ? Math.hypot(...z) : z[0]);
  const tip = put(size(rest) * Math.sqrt(items - M), size(marked) * Math.sqrt(M));
  polyline(c, [[x, y], tip], theme.strong, 3);
  disc(c, ...tip, 5, theme.strong);
}

function chart(c, { frame, params, w, h, theme }) {
  const { steps, best, success, found } = frame;
  const search = searchOf(params);
  const real = slipping(search, params.slip / 100);
  const end = Math.max(4, Math.ceil(2.4 * (search.best + 1)), Math.ceil(steps / 4) * 4);
  const [x, y] = [(k) => 5 + (k / end) * (w - 10), (v) => h - 5 - v * (h - 12)];
  polyline(c, [[0, y(0)], [w, y(0)]], theme.rule, 1);
  // Between two steps as well: turning a sign changes no chance, and the reflection does all of it.
  const each = Math.max(8, Math.ceil(240 / end));
  polyline(c, Array.from({ length: each * end + 1 }, (_, i) => [x(i / each), y(real.success(i / each))]), theme.soft, 1.5);
  polyline(c, Array.from({ length: end + 1 }, (_, k) => [x(k), y(search.classical(Math.min(k, search.items)))]), theme.soft, 1.5, [5, 5]);
  const every = Math.ceil(end / 60);
  for (let k = 0; k <= end; k += every) disc(c, x(k), y(real.success(k)), k === best ? 4 : 2.5, k === best ? theme.strong : theme.bar);
  if (!found) {
    polyline(c, [[x(steps), y(0)], [x(steps), y(success)]], theme.strong, 1.5);
    disc(c, x(steps), y(success), 4.5, theme.strong);
  }
}
