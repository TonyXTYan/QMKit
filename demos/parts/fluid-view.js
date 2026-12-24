// The picture of demos/quantum-fluid.js: the fluid, its energy by scale and over time, and beside them as many more views as are asked for. It takes what the
// frame of fluid-run.js holds and nothing else.

import { ANY, ROW } from "./fluid-run.js";
import { axes, decades, even, legend, ratios, round, upTo } from "../kit/axes.js";
import { chosen } from "../kit/define.js";
import { SANS, disc, pixels, polyline } from "../kit/draw.js";
import { mapOf } from "../kit/maps.js";
import { HUES, hues, level } from "../kit/plain.js";

const { PI } = Math;
const M = 12;
const LOWEST = 5; // decades that the spectrum shows
const DEEP = 7; // and the pictures of waves
/** What else there is to see: its name and what draws it. */
const VIEWS = {
  fluid: { name: () => "The fluid", square: true },
  push: { name: ({ frame }) => `Potential ±${sized(frame.deep)}`, square: true },
  pushk: { name: () => "Potential, k-space", square: true },
  waves: { name: () => "Fluid, k-space", square: true },
  flux: { name: () => "Who feeds the large scales" },
};
const sized = (v) => (v > 0 ? `${v < 0.0995 ? (100 * v).toFixed(v < 0.00995 ? 2 : 1) : Math.round(100 * v)}% of μ` : "0");
const micro = (v) => `${v < 9.95 ? v.toFixed(1) : Math.round(v)} µm`;
export const NAMES = { vortical: "Vortices", sound: "Sound", pressure: "Quantum pressure", squeezed: "Squeezing", kinetic: "All kinetic" };

/** Where everything goes. A wide picture has the large view at the left and the charts at the right, a tall one has them below it. */
export function lay({ w, h, room = 0, head = 0, params }) {
  const views = chosen(params.views).filter((v) => v !== params.large);
  if (params.large !== "fluid") views.unshift("fluid");
  const top = head ? head + 6 : M;
  const free = h - top - (room ? room + 8 : M);
  const wide = w > 1.25 * free;
  const small = (x, y, width, high) => { // a row of small views
    const each = Math.min((width - 10 * (views.length - 1)) / Math.max(views.length, 1), 1.5 * high);
    const side = Math.min(each, high - 16);
    return views.map((name, i) => [name, [x + i * (each + 10) + (VIEWS[name].square ? (each - side) / 2 : 0), y + 16, VIEWS[name].square ? side : each, side]]);
  };
  // What a chart needs around it, for numbers and names. A small picture has the numbers only, or not even those.
  const frame = (x, y, width, high, double) => {
    const [full, some] = [width > 270 && high > 165, width > 150 && high > 70];
    const [l, r, t, b] = full ? [50, double ? 44 : 10, double ? 18 : 48, 32] : some ? [32, double ? 24 : 6, 16, 15] : [2, 2, 14, 2];
    return { at: [x + l, y + t, Math.max(width - l - r, 10), Math.max(high - t - b, 10)], names: [x + (full ? 4 : 2), y + 11, width - 4], full, some };
  };
  if (wide) {
    const side = Math.min(free, 0.62 * (w - 3 * M));
    const left = M;
    const x = left + side + 1.5 * M;
    const width = Math.min(w - x - M, 760);
    const tall = Math.max(side, Math.min(free, 1.15 * side));
    const y = top + (free - tall) / 2;
    const under = views.length ? Math.min(0.34 * tall, (width - 10 * (views.length - 1)) / Math.min(views.length, 3) + 16) : 0;
    const each = (tall - under - (views.length ? 10 : 0) - 8) / 2;
    return { large: [left, top + (free - side) / 2, side], charts: [frame(x, y, width, each, false), frame(x, y + each + 8, width, each, true)], small: small(x, y + 2 * each + 18, width, under) };
  }
  const side = Math.min(w - 2 * M, Math.max(0.5 * free, free - 380));
  const y = top + side + 8;
  const left = top + free - y;
  const under = views.length ? Math.min(0.32 * left, 150) : 0;
  const each = left - under - (views.length ? 8 : 0);
  const large = [(w - side) / 2, top, side];
  const views_ = small(M, y + each + 8, w - 2 * M, under);
  if (each < 230 && w > 300) { // side by side where they cannot stand one above the other
    const width = (w - 3 * M) / 2;
    return { large, charts: [0, 1].map((i) => frame(M + i * (width + M), y, width, each, i === 1)), small: views_ };
  }
  return { large, charts: [frame(4, y, w - 8, each / 2 - 4, false), frame(4, y + each / 2 + 4, w - 8, each / 2 - 4, true)], small: views_ };
}
const placed = (state) => {
  const { large, small } = lay(state);
  return state.params.large === "fluid" ? large : small.find(([name]) => name === "fluid")[1];
};
/** Where the wave numbers of the spectrum stand. */
const along = ({ k }, [x, , w]) => {
  const [low, high] = [Math.log(k[0]), Math.log(k.at(-1))];
  return { X: (v) => x + ((Math.log(v) - low) / (high - low)) * w, back: (at) => Math.exp(low + ((at - x) / w) * (high - low)) };
};
const curves = (params) => ["vortical", "sound", "pressure", ...(params.spectrum === "phase" ? ["kinetic"] : [])];

// --- a hand on it --------------------------------------------------------------------------------------------------------------------------
const placeOf = (at, state) => {
  const [x, y, side] = placed(state);
  const { edge } = state.frame;
  const own = side * (1 - 2 * edge);
  return [(at.x - x - side * edge) / own - 0.5, 0.5 - (at.y - y - side * edge) / own];
};
/** The end of the loop's band that is under a pointer in the spectrum. */
function endAt(at, state) {
  const { frame, params } = state;
  const { at: rect } = lay(state).charts[0];
  if (!["all", "camera"].includes(params.loop) || params.form === "lattice" || at.y < rect[1] || at.y > rect[1] + rect[3]) return null;
  const { X } = along(frame, rect);
  const near = ["finest", "coarsest"].map((name) => [name, Math.abs(X((2 * PI * frame.unit.length) / params[name]) - at.x)]).filter(([name]) => name === "finest" || params.coarsest < ANY);
  const [name, far] = near.sort((a, b) => a[1] - b[1])[0];
  return far < (at.touch ? 22 : 9) ? name : null;
}
function drag(name, at, state, view) {
  const { back } = along(state.frame, lay(state).charts[0].at);
  const long = (2 * PI * state.frame.unit.length) / back(at.x);
  const { min, max } = view.demo.params[name];
  const { finest, coarsest } = state.params;
  view.set({ [name]: name === "finest" ? Math.min(Math.max(long, min), Math.min(max, 0.8 * coarsest)) : Math.min(Math.max(long, 1.25 * finest, min), max) });
}
function drop(state, view) {
  state.keep.end = null;
  if (!state.keep.held) return;
  state.keep.held = null;
  view.act("hold", null);
}
export const hand = {
  down(at, state, view) {
    const named = state.keep.legend?.find(([, y, from, to]) => Math.abs(at.y - y + 4) < 11 && at.x > from - 4 && at.x < to + 4);
    if (named) {
      const now = chosen(state.params.curves);
      view.set({ curves: (now.includes(named[0]) ? now.filter((v) => v !== named[0]) : [...now, named[0]]).join("+") || "none" });
      return true;
    }
    state.keep.end = endAt(at, state);
    if (state.keep.end) return true;
    const place = placeOf(at, state);
    if (place.some((v) => Math.abs(v) > 0.5)) return false;
    state.keep.held = place;
    view.act("hold", place);
    return true;
  },
  move(at, state, view) {
    if (state.keep.end) return drag(state.keep.end, at, state, view);
    if (!state.keep.held) return false;
    state.keep.held = placeOf(at, state);
    view.act("hold", state.keep.held);
    return true;
  },
  up: (at, state, view) => drop(state, view),
  cancel: (at, state, view) => drop(state, view),
  leave: (at, state, view) => drop(state, view),
  key(name, state, view) {
    const way = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] }[name];
    if (!way) return name === "Escape" && state.keep.held ? drop(state, view) : false;
    const [x, y] = state.keep.held ?? [0, 0];
    state.keep.held = [x + 0.05 * way[0], y + 0.05 * way[1]].map((v) => Math.min(Math.max(v, -0.47), 0.47));
    view.act("hold", state.keep.held);
    return true;
  },
};

// --- the whole -----------------------------------------------------------------------------------------------------------------------------
export function draw(c, state) {
  const { params, keep } = state;
  const { large, charts, small } = lay(state);
  c.font = `12px ${SANS}`;
  keep.legend = [];
  square(c, state, params.large, large, true);
  for (const [name, [x, y, w, h]] of small) {
    if (h < 24) continue;
    c.fillStyle = state.theme.soft;
    c.textAlign = "left";
    c.fillText(fitted(c, VIEWS[name].name(state), w + (VIEWS[name].square ? 8 : 0)), x, y - 4);
    if (VIEWS[name].square) square(c, state, name, [x, y, h], false);
    else flux(c, state, [x, y, w, h - 14]);
  }
  spectrum(c, state, charts[0]);
  course(c, state, charts[1]);
}
function fitted(c, text, wide) {
  let out = text;
  while (out.length > 3 && c.measureText(out).width > wide) out = out.slice(0, -1);
  return out === text ? out : `${out.slice(0, -1).trimEnd()}…`;
}
function square(c, state, name, at, large) {
  if (name === "fluid") fluid(c, state, at, large);
  else if (name === "push") push(c, state, at, large);
  else waves(c, state, name, at, large);
}
/** A line of words in a corner of a view, on a piece of paper that lets it be read. */
function note(c, theme, words, x, y, way = 1) {
  const wide = c.measureText(words).width;
  c.fillStyle = theme.sheer(0.72);
  c.fillRect(way > 0 ? x - 5 : x - wide - 5, y - 13, wide + 10, 18);
  c.fillStyle = theme.ink;
  c.textAlign = way > 0 ? "left" : "right";
  c.fillText(words, x, y);
}

/** How the loop answers, as a formula and in words. */
export function control({ loop, form, finest, coarsest, grating, delay }) {
  if (loop === "off") return null;
  if (loop === "warm") return { formula: "", words: "A warm cloud, no potential" };
  const band = form === "lattice" ? `at ${micro(grating)}` : coarsest < ANY ? `${micro(finest)} to ${micro(coarsest)}` : `longer than ${micro(finest)}`;
  const [formula, name] = {
    even: ["V = (2Γ/k²) ∂n/∂t", "Band-selective damping"], scatter: ["V ∝ (1/k) ∂n/∂t", "Damping as by thermal atoms"], local: ["V ∝ ∂n/∂t", "Local damping"],
    lattice: ["V = a(t) cos(Kr + φ(t))", "Damping lattice"], switch: ["V = ±V₀ or 0", "Switched light"],
  }[form];
  return { formula, words: `${name}, ${band}${loop === "camera" ? ", by camera" : ""}${delay > 0 ? `, ${delay.toFixed(2)} ms late` : ""}` };
}

function fluid(c, state, [x, y, side], large) {
  const { frame, params, theme, keep, ratio = 1 } = state;
  field(c, frame, { at: [x, y, side, side], theme, keep: (keep.field ??= {}), params, fine: large && frame.size < 0.8 * side * ratio });
  const own = side * (1 - 2 * frame.edge);
  const put = (a, b) => [x + side * frame.edge + (a + 0.5) * own, y + side * frame.edge + (0.5 - b) * own];
  if (params.show !== "bare") {
    const r = Math.min(Math.max(side / 150, 2), 4);
    for (const { trail, x: a, y: b } of frame.vortices) {
      const points = [];
      for (let i = 0; i < trail.length; i += 2) points.push(put(trail[i], trail[i + 1]));
      polyline(c, [...points, put(a, b)], theme.veil(0.45), 1);
    }
    for (const { x: a, y: b, sign } of frame.vortices) disc(c, ...put(a, b), r, sign > 0 ? theme.strong : theme.paper, sign > 0 ? theme.paper : theme.strong, 1.4);
    for (const { x: a, y: b, r: wide } of frame.beams) if (wide) disc(c, ...put(a, b), wide * own, null, theme.veil(0.8), 1.2);
  }
  if (frame.hand) { // the way of a beam in the hand, how fast it goes, and where the hand is
    const { path, x: a, y: b, speed } = frame.hand;
    const points = [];
    for (let i = 0; i < path.length; i += 2) points.push(put(path[i], path[i + 1]));
    polyline(c, [...points, put(a, b)], theme.veil(0.8), 1.4, [4, 3]);
    if (keep.held && large) {
      polyline(c, [put(a, b), put(...keep.held)], theme.veil(0.5), 1);
      const [u, v] = put(a, b);
      note(c, theme, `${speed.toFixed(2)} c`, u + 14, v - 10);
    }
  }
  if (!large || side < 230) return;
  note(c, theme, `t = ${frame.late.toFixed(1)} ms`, x + 12, y + 22);
  const now = control(params);
  if (now) note(c, theme, fitted(c, frame.waits ? `${now.words}, from ${params.wait.toFixed(1)} ms` : now.words, side - 24), x + 12, y + side - 12);
  if (params.show === "density") bar(c, theme, params.colours, [x + side - 122, y + 11, 78, 9], "0", "1.3 n₀");
}
function bar(c, theme, name, [x, y, w, h], from, to) {
  const wide = c.measureText(to).width;
  c.fillStyle = theme.sheer(0.72);
  c.fillRect(x - 16, y - 5, w + wide + 28, h + 11);
  const map = mapOf(name, theme);
  const n = 40;
  for (let i = 0; i < n; i++) {
    const m = 3 * Math.round((255 * i) / (n - 1));
    c.fillStyle = `rgb(${map[m]} ${map[m + 1]} ${map[m + 2]})`;
    c.fillRect(x + (i * w) / n, y, w / n + 0.5, h);
  }
  c.fillStyle = theme.ink;
  c.textAlign = "right";
  c.fillText(from, x - 4, y + 9);
  c.textAlign = "left";
  c.fillText(to, x + w + 5, y + 9);
}
/** How bright a density is beside its phase: ripples of a few percent have to show beside holes. */
const shade = (n) => 0.62 * Math.min(n, 1.6) ** 3;
function field(c, { data, size }, { at, theme, keep, params, fine }) {
  const by = fine ? 2 : 1;
  const wide = by * size - (by - 1);
  const { ground, light } = theme;
  const turn = HUES / (2 * PI);
  const map = params.show === "density" ? mapOf(params.colours, theme) : null;
  const plain = map && params.colours === "grey";
  pixels(c, { width: wide, height: wide, at, keep, fill: (out) => {
    for (let i = 0; i < wide; i++) {
      const [i0, i1] = [i >> (by - 1), Math.min((i + by - 1) >> (by - 1), size - 1)];
      for (let j = 0; j < wide; j++) {
        const [j0, j1] = [j >> (by - 1), Math.min((j + by - 1) >> (by - 1), size - 1)];
        const p = 2 * (i0 * size + j0), q = 2 * (i1 * size + j0), r = 2 * (i0 * size + j1), s = 2 * (i1 * size + j1);
        const a = (data[p] + data[q] + data[r] + data[s]) / 4, b = (data[p + 1] + data[q + 1] + data[r + 1] + data[s + 1]) / 4;
        const o = 4 * ((wide - 1 - j) * wide + i);
        const n = a * a + b * b;
        out[o + 3] = 255;
        if (map) {
          const m = 3 * Math.min(Math.round((plain ? shade(n) : n / 1.3) * 255), 255);
          out[o] = map[m];
          out[o + 1] = map[m + 1];
          out[o + 2] = map[m + 2];
          continue;
        }
        const shown = Math.min(shade(n), 1);
        const hue = 3 * ((Math.round(Math.atan2(b, a) * turn) + HUES) % HUES);
        for (let k = 0; k < 3; k++) out[o + k] = level(Math.min(Math.max(ground[k] + (1.25 * hues[hue + k] - ground[k]) * (light ? Math.min(1.25 * shown, 1) : shown), 0), 1));
      }
    }
  } });
}
/** Bytes of a colour that is written as #rrggbb. */
const bytes = (hex) => [1, 3, 5].map((i) => parseInt(hex.slice(i, i + 2), 16));

/** What the loop shines on the fluid: one hue where it pushes the atoms away, another where it draws them in. These hues are no phases. */
function push(c, state, [x, y, side], large) {
  const { frame, params, theme, keep } = state;
  const { push: v, size, deep } = frame;
  const ends = [theme.apart[1], theme.apart[0]].map(bytes);
  const paper = [0, 1, 2].map((k) => theme.tone(k, 0));
  if (v) {
    pixels(c, { width: size, height: size, at: [x, y, side, side], keep: (keep.push ??= {}), fill: (out) => {
      for (let i = 0, p = 0; i < size; i++) {
        for (let j = 0; j < size; j++, p++) {
          const s = deep ? v[p] / deep : 0;
          const end = ends[s > 0 ? 0 : 1];
          const o = 4 * ((size - 1 - j) * size + i);
          for (let k = 0; k < 3; k++) out[o + k] = paper[k] + (end[k] - paper[k]) * Math.sqrt(Math.abs(s));
          out[o + 3] = 255;
        }
      }
    } });
  }
  c.strokeStyle = theme.rule;
  c.lineWidth = 1;
  c.strokeRect(x, y, side, side);
  if (!large && side > 90 && !deep) {
    c.fillStyle = theme.soft;
    c.textAlign = "center";
    c.fillText(control(params) || params.feed ? "none yet" : "no loop", x + side / 2, y + side / 2 + 4);
  }
  if (!large || side < 230) return;
  const now = control(params);
  note(c, theme, `t = ${frame.late.toFixed(1)} ms`, x + 12, y + 22);
  note(c, theme, `up to ±${sized(deep)}`, x + side - 12, y + 22, -1);
  if (now) note(c, theme, fitted(c, `${now.formula ? `${now.formula}: ` : ""}${now.words}`, side - 24), x + 12, y + side - 12);
}
/** A picture over kx and ky, with none in the middle, and circles at the ends of the loop's band. */
function waves(c, state, name, [x, y, side], large) {
  const { frame, params, theme, keep } = state;
  const it = name === "waves" ? frame.waves : frame.pushed;
  const map = mapOf(params.colours === "grey" ? "grey" : "lipari", theme);
  // The potential has waves of the loop's own lengths only, so its picture goes no farther than those need.
  const finest = Math.min(params.form === "lattice" ? params.grating : params.finest, params.feed > 0 ? params.feedAt : ANY);
  const share = it && name === "pushk" ? Math.min((1.8 * 2 * PI * frame.unit.length) / finest / it.reach, 1) : 1;
  const reach = it && share * it.reach;
  if (it) {
    const { data, size: all, there } = it;
    const half = Math.max(Math.round((share * all) / 2), 6);
    const [size, from] = [Math.min(2 * half, all), Math.max(Math.floor(all / 2) - half, 0)];
    pixels(c, { width: size, height: size, at: [x, y, side, side], keep: (keep[`${name}${size}`] ??= {}), fill: (out) => {
      for (let i = 0; i < size; i++) {
        for (let j = 0; j < size; j++) {
          const m = there ? 3 * Math.round(255 * Math.max(1 + data[(i + from) * all + j + from] / DEEP, 0)) : 0;
          const o = 4 * ((size - 1 - j) * size + i);
          for (let k = 0; k < 3; k++) out[o + k] = map[m + k];
          out[o + 3] = 255;
        }
      }
    } });
    if (["all", "camera"].includes(params.loop) && params.form !== "lattice") {
      const [mx, my] = [x + side / 2, y + side / 2];
      for (const long of [params.finest, ...(params.coarsest < ANY ? [params.coarsest] : [])]) {
        const r = ((2 * PI * frame.unit.length) / long / reach) * (side / 2);
        if (r < side / 2) polyline(c, Array.from({ length: 49 }, (_, i) => [mx + r * Math.cos((PI * i) / 24), my + r * Math.sin((PI * i) / 24)]), theme.apart[0], 1.2, [4, 3]);
      }
    }
  }
  c.strokeStyle = theme.rule;
  c.lineWidth = 1;
  c.strokeRect(x, y, side, side);
  if (!large || side < 230 || !it) return;
  note(c, theme, `t = ${frame.late.toFixed(1)} ms`, x + 12, y + 22);
  note(c, theme, `${name === "waves" ? "Atoms" : "Potential squared"} at each k, on a scale of ${DEEP} powers of ten`, x + 12, y + side - 12);
  note(c, theme, `kx and ky to ±${(reach / frame.unit.length).toFixed(1)} /µm`, x + side - 12, y + 22, -1);
}

/** Energy at each length scale, both by ratios. The ends of both axes hold still. */
function spectrum(c, state, { at: rect, names, full, some }) {
  const { frame, params, theme, keep, hands } = state;
  const { k, lines, most, response, unit, acts, side } = frame;
  const [x, y, w, h] = rect;
  const { X } = along(frame, rect);
  const top = Math.ceil(Math.log10(Math.max(most.spectrum, 1e-9)) + 0.45);
  const Y = (v) => y + h * Math.min(Math.max((top - Math.log10(Math.max(v, 1e-30))) / LOWEST, 0), 1);
  if (response) { // how strongly the loop acts at each length, as a hill from the bottom, and where it feeds from the top
    for (const [way, base] of [[1, y + h], [-1, y]]) {
      const points = Array.from(k, (v, i) => [X(v), base - way * 0.92 * h * Math.max(way * response[i], 0)]);
      c.beginPath();
      c.moveTo(x, base);
      for (const p of points) c.lineTo(...p);
      c.lineTo(x + w, base);
      c.closePath();
      c.fillStyle = theme.veil(acts ? 0.11 : 0.05);
      c.fill();
    }
    if (hands && ["all", "camera"].includes(params.loop) && params.form !== "lattice") {
      for (const long of [params.finest, ...(params.coarsest < ANY ? [params.coarsest] : [])]) {
        const at = X((2 * PI * unit.length) / long);
        if (at < x || at > x + w) continue;
        polyline(c, [[at, y], [at, y + h]], theme.veil(0.4), 1);
        c.fillStyle = theme.soft;
        c.fillRect(at - 2.5, y + h / 2 - 9, 5, 18);
      }
    }
  }
  const [low, high] = [k[0], k.at(-1)].map((v) => v / unit.length); // in 1/µm
  axes(c, theme, rect, {
    bottom: some && { at: (v) => X(v * unit.length), ticks: ratios(low, high), name: full && "Wave number k, 1/µm" },
    top: full && { at: (v) => X((2 * PI * unit.length) / v), ticks: [200, 100, 50, 20, 10, 5, 2, 1].map((v) => [v, String(v)]), name: "Length 2π/k, µm" },
    left: some && { at: Y, ticks: decades(top - LOWEST, top), name: full && "Energy per k, nK·µm" },
  });
  // Slopes to compare with, set above the curve and not laid over it.
  const shown = chosen(params.curves);
  const guide = (from, to, slope, words) => {
    let base = 0;
    k.forEach((v, i) => v > 0.8 * from && v < 1.25 * to && (base = Math.max(base, lines.vortical[i] / v ** slope)));
    base *= 1.8;
    if (!(base * from ** slope > 10 ** (top - LOWEST)) || base * from ** slope > 10 ** top || from < 1.5 * k[0]) return;
    const [a, b] = [[X(from), Y(base * from ** slope)], [X(to), Y(base * to ** slope)]];
    polyline(c, [a, b], theme.soft, 1, [5, 4]);
    c.fillStyle = theme.soft;
    c.textAlign = "left";
    c.fillText(words, Math.min((a[0] + b[0]) / 2 + 5, x + w - c.measureText(words).width - 4), Math.max((a[1] + b[1]) / 2 - 3, y + 11));
  };
  if (full && shown.includes("vortical") && side > 90 && frame.vortices.length > 1 && frame.energies.vortical > frame.energies.sound) {
    guide(0.09, 0.32, -5 / 3, "slope −5/3");
    guide(0.6, 1.7, -3, "slope −3");
  }
  const colours = { vortical: theme.apart[0], sound: theme.apart[1], pressure: theme.apart[2], kinetic: theme.ink };
  const all = curves(params);
  for (const name of [...all].reverse()) {
    if (!shown.includes(name) || !lines[name]) continue;
    const points = [];
    k.forEach((v, i) => points.push([X(v), Y(lines[name][i])]));
    polyline(c, points, colours[name], name === "vortical" ? 2.2 : 1.6);
  }
  const list = all.map((name) => [NAMES[name], colours[name], name === "vortical" ? 2.2 : 1.6, [], !shown.includes(name)]);
  legend(c, theme, list, names).forEach((it, i) => it && keep.legend?.push([all[i], names[1], ...it]));
  if (full && params.average > 0) {
    c.fillStyle = theme.soft;
    c.textAlign = "right";
    c.fillText(`mean of ${params.average < 10 ? +params.average.toFixed(1) : Math.round(params.average)} ms`, x + w - 6, y + 14);
  }
}
/** The energies over time, on the axis at the left, and how many vortices there were, on the one at the right. */
function course(c, state, { at: rect, names, full, some }) {
  const { frame: { history, most, late }, params, theme, keep } = state;
  const [x, y, w, h] = rect;
  const [to, long] = [Math.max(late, params.span), params.span];
  const shown = chosen(params.curves);
  const parts = ["vortical", "sound", "pressure", "squeezed"];
  const colours = { vortical: theme.apart[0], sound: theme.apart[1], pressure: theme.apart[2], squeezed: theme.bar };
  const energy = round(1.05 * Math.max(...parts.map((name) => (shown.includes(name) ? most[name] : 0)), 0.01));
  const number = round(1.05 * Math.max(most.number, 4));
  const X = (t) => x + ((t - to + long) / long) * w;
  const rows = history.length / ROW;
  let first = 0;
  while (first < rows - 2 && history[ROW * (first + 1)] < to - long) first++;
  const line = (column, top) => {
    const points = [];
    for (let i = first; i < rows; i++) points.push([X(history[ROW * i]), y + h - (Math.max(history[ROW * i + column], 0) / top) * h]);
    if (points.length) points.push([X(late), points.at(-1)[1]]); // up to now
    if (points.length > 1 && points[0][0] < x) { // cut off at the left end
      const [[a, b], [u, v]] = points;
      points[0] = [x, b + ((v - b) * (x - a)) / Math.max(u - a, 1e-9)];
    }
    return points;
  };
  axes(c, theme, rect, {
    bottom: some && { at: X, ticks: even(to - long, to), name: full && "Time, ms" },
    left: some && { at: (v) => y + h - (v / energy) * h, ticks: upTo(energy), name: full && "Energy, nK an atom" },
    right: some && { at: (v) => y + h - (v / number) * h, ticks: upTo(number).filter(([v]) => Number.isInteger(v)), name: full && "Number of vortices" },
  });
  if (rows > 0) {
    polyline(c, line(5, number), theme.rule, 1);
    polyline(c, line(6, number), theme.ink, 1.6, [2, 3]);
    parts.forEach((name, i) => shown.includes(name) && polyline(c, line(1 + i, energy), colours[name], name === "vortical" ? 2.2 : 1.6));
  }
  const list = [["Number", theme.ink, 1.6, [2, 3]], ...parts.map((name) => [NAMES[name], colours[name], name === "vortical" ? 2.2 : 1.6, [], !shown.includes(name)])];
  legend(c, theme, list, names).forEach((it, i) => it && i && keep.legend?.push([parts[i - 1], names[1], ...it]));
}

/** What gives energy to the motion at large scales, for each scale. */
export function chart(c, { frame, theme, w, h }) {
  c.font = `12px ${SANS}`;
  flux(c, { frame, theme }, [2, 14, Math.max(w - 4, 10), Math.max(h - 30, 10)]);
}
function flux(c, { frame: { flows, unit }, theme }, [x, y, w, h]) {
  const parts = [["rest", theme.soft, 1.5, [6, 4]], ["up", theme.strong, 2.2, []]];
  // As shares of the energy that the motion at that scale holds, or the fine scales, which hold most, would hide the others.
  const least = 0.02 * Math.max(...flows.map((f) => f.held)) + 1e-3;
  const all = flows.map((f) => ({ K: f.K, up: f.up / (f.held + least), rest: (f.beams + f.pressure + f.loop) / (f.held + least) }));
  const top = round(1.05 * Math.max(...all.flatMap((f) => [Math.abs(f.up), Math.abs(f.rest)]), 0.5));
  const [low, high] = [Math.log(flows[0].K), Math.log(flows.at(-1).K)];
  const X = (K) => x + ((Math.log(K) - low) / (high - low)) * w;
  const Y = (v) => y + h / 2 - (v / top) * (h / 2);
  axes(c, theme, [x, y, w, h], { bottom: { at: (v) => X((2 * PI * unit.length) / v), ticks: [1, 2, 5, 10, 20, 50, 100].reverse().map((v) => [v, `${v}${v === 10 ? " µm" : ""}`]) } });
  polyline(c, [[x, Y(0)], [x + w, Y(0)]], theme.rule, 1);
  for (const [name, colour, wide, dash] of parts) polyline(c, all.map((f) => [X(f.K), Y(f[name])]), colour, wide, dash);
  c.fillStyle = theme.soft;
  c.textAlign = "left";
  if (h > 60) c.fillText(`+${top} a second`, x + 4, y + 12);
}
