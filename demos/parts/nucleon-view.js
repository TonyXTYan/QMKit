// The picture of protons and neutrons as three quark lines, in the Standard Model lab: what happens large, the four things to pick from along the top, and a chart under or beside it.

import { disc, polyline } from "../kit/draw.js";
import { kindOf } from "./standard-model.js";
import { along, lettered, letters, runners, strand } from "./diagram-picture.js";
import { lineIn, vertexIn } from "./diagram-colours.js";
import { EVENTS, quarkLines } from "./nucleons.js";
import { coloured, inside, room, words } from "./standard-model-view.js";

const { max, min } = Math;
const FULL = { n: "neutron", p: "proton" };

/** Where things stand: the cards, the large picture and the chart. */
export function nucleonPlaces(state) {
  const [x, y, w, h] = room(state);
  const small = h < 300; // on a slide
  const wide = w > 1.15 * h && (w >= 560 || small);
  const n = EVENTS.length;
  const high = small ? 0 : min(0.17 * h, w >= 560 ? 112 : 66);
  const each = (w - 16) / n;
  const cards = small ? [] : EVENTS.map((_, i) => [x + 8 + i * each, y, each - 6, high]);
  const top = y + high + (small ? 0 : 12);
  const left = h - (top - y);
  if (small || (wide && left < 330)) return { cards, picture: [x, top, 0.56 * w, left], chart: [x + 0.57 * w, top, 0.43 * w - 6, left] };
  const share = wide ? 0.6 : 0.52;
  const broad = min(w - 8, 2.9 * share * left); // longer lines would only be flatter
  return { cards, picture: [x + (w - broad) / 2, top, broad, share * left], chart: [x + 4, top + share * left + 4, w - 12, (1 - share) * left - 4] };
}

/** One of the pictures in a rectangle. Without `names` it is a stamp. */
function lines(c, it, [x, y, w, h], theme, { names = true, phase = 0, front = null, colour = theme.ink } = {}) {
  const roomy = w > 560;
  const side = names ? (roomy ? 118 : 62) : 8;
  const at = ([a, b]) => [x + side + a * (w - 2 * side), y + b * h];
  const size = names ? 1 : 0.5;
  // Gluons hold the quarks together all the time. They stand behind everything else.
  if (names) for (const [a, from, to] of it.holds) strand(c, "gluon", along([at([a, from]), at([a, to])]), theme.hue ? lineIn(theme, theme.ink, "g") : theme.rule, { size: 0.62, width: 1.4 });
  const ways = [];
  for (const { code, path, ends, name } of it.lines) {
    const points = path.map(at);
    const way = along(points);
    const kind = kindOf(code).kind;
    way.arrowAt = path.length > 2 ? 0.16 : path[0][0] === 0 && path[1][0] === 1 ? 0.5 : 0.55;
    strand(c, kind, way, lineIn(theme, colour, code), { size, phase, back: code.endsWith("~"), width: 1.8 });
    ways.push(way);
    if (!names) continue;
    const [p, q] = [points[0], points.at(-1)];
    if (ends?.[0]) lettered(c, letters(ends[0]), p[0] - 9, p[1], { size: 17, colour, align: "right" });
    if (ends?.[1]) lettered(c, letters(ends[1]), q[0] + 9, q[1], { size: 17, colour, align: "left" });
    if (name) {
      const [mx, my, , ty] = way.at(0.5);
      lettered(c, name, mx + (ty * ty > 0.7 ? 20 : 15), my + (ty * ty > 0.7 ? 0 : 15), { size: 16, colour });
    }
  }
  for (const spot of it.spots) disc(c, ...at(spot), names ? 4.5 : 2.3, vertexIn(theme, colour, it.lines.some((l) => l.code === "A") ? "ffA" : "ffW"));
  if (!names) return;
  for (const [id, end, from, to] of it.groups) {
    const s = end ? 1 : -1;
    const [px, a] = at([end, from]);
    const b = at([end, to])[1];
    const edge = px + s * 30;
    polyline(c, [[edge - 5 * s, a - 9], [edge, a - 9], [edge, b + 9], [edge - 5 * s, b + 9]], theme.soft, 1.3);
    if (roomy) words(c, FULL[id], edge + s * 9, (a + b) / 2 + 5, theme.strong, { size: 15, bold: true, align: end ? "left" : "right" });
    else lettered(c, id, edge + s * 13, (a + b) / 2, { size: 19, colour: theme.strong });
  }
  if (it.pair) {
    const [mx, my] = at(it.pair.slice(1));
    const wide = 0.1 * (w - 2 * side);
    polyline(c, [[mx + wide - 7, my - 0.13 * h], [mx + wide, my - 0.13 * h], [mx + wide, my + 0.1 * h], [mx + wide - 7, my + 0.1 * h]], theme.soft, 1.3);
    lettered(c, it.pair[0], mx + wide + 18, my - 0.015 * h, { size: 18, colour: theme.strong });
  }
  if (front !== null) runners(c, ways, at([front, 0])[0], theme);
}

/** How long one run from left to right takes, and the rest after it, in seconds. */
const RUN = [3.4, 0.7];
export const nucleons = coloured((c, state) => {
  const { frame, params, theme, t, still } = state;
  const it = nucleonPlaces(state);
  it.cards.forEach((box, i) => {
    const [id, name] = EVENTS[i];
    const on = id === params.event;
    c.strokeStyle = on ? theme.strong : theme.line;
    c.lineWidth = on ? 1.8 : 1;
    c.strokeRect(...box);
    const titled = box[2] > 190 && box[3] > 70;
    lines(c, quarkLines(id), [box[0] + 2, box[1] + 5, box[2] - 4, box[3] - 10 - (titled ? 18 : 0)], theme, { names: false, colour: on ? theme.strong : theme.soft });
    if (titled) words(c, name, box[0] + box[2] / 2, box[1] + box[3] - 8, on ? theme.ink : theme.soft, { size: 12, align: "center" });
  });
  const u = (t % (RUN[0] + RUN[1])) / RUN[0];
  lines(c, frame.quarks, it.picture, theme, { phase: still ? 0.2 : 0.7 * t, front: still || u > 1 ? null : u });
  if (it.chart[3] > 90) state.plot(c, it.chart, theme);
});
/** A press picks a card, or the quark that the photon goes to. */
export function pressNucleons(p, state, view) {
  const it = nucleonPlaces(state);
  const card = it.cards.findIndex((box) => inside(p, box));
  if (card >= 0) {
    view.set({ event: EVENTS[card][0] });
    return true;
  }
  if (state.params.event !== "hit" || !inside(p, it.picture)) return false;
  const [, y, , h] = it.picture;
  const ys = quarkLines("hit").lines.slice(0, 3).map(({ path }) => y + path[0][1] * h);
  const near = ys.map((v) => Math.abs(v - p.y));
  if (min(...near) > max(16, 0.08 * h)) return false;
  view.set({ struck: near.indexOf(min(...near)) + 1 });
  return true;
}
