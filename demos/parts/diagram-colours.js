// The colour schemes of the Standard Model lab: what a line, a vertex and a term are coloured by. The colours themselves are in kit/style.js. They are no phases: only the arrows
// that add up have a colour that means one, whichever scheme is on.

import { SANS, polyline } from "../kit/draw.js";
import { kindOf, vertexOf } from "./standard-model.js";

const { abs, round } = Math;
/** The settings, each with its words. */
export const SCHEMES = [["plain", "None"], ["particles", "By particle"], ["forces", "By force"], ["charge", "By electric charge"], ["generation", "By generation"]];

const MATTER = ["quark", "lepton", "neutrino"];
const CARRIERS = ["photon", "gluon", "W", "higgs"];
const carrier = (kind) => CARRIERS.indexOf(kind === "Z" ? "W" : kind);
/** Which force acts at a vertex, as a place in CARRIERS. A Higgs line makes it the Higgs', and W, photon and Z together the weak one's. */
function forceAt(id) {
  const { legs } = vertexOf(id);
  if (legs.includes("H")) return 3;
  if (legs.includes("g")) return 1;
  return legs.includes("A") && !legs.includes("Z") ? 0 : 2;
}
const GENERATION = { e: 0, ve: 0, u: 0, d: 0, m: 1, vm: 1, c: 1, s: 1, l: 2, vt: 2, t: 2, b: 2 };
const third = (v) => round(3 * abs(v)); // 0 to 3

/** For each scheme the colour of a line and of a vertex, or null where the scheme says nothing about it, and the key. */
const made = {
  particles: ({ matter, carriers }) => ({
    line: (code) => {
      const { kind } = kindOf(code);
      return matter[MATTER.indexOf(kind)] ?? carriers[carrier(kind)] ?? null;
    },
    vertex: () => null,
    key: [[matter[0], "quarks"], [matter[1], "charged leptons"], [matter[2], "neutrinos"], [carriers[0], "photon"], [carriers[1], "gluon"], [carriers[2], "W and Z"], [carriers[3], "Higgs"]],
  }),
  forces: ({ carriers }) => ({
    line: (code) => carriers[carrier(kindOf(code).kind)] ?? null,
    vertex: (id) => carriers[forceAt(id)],
    key: [[carriers[0], "electromagnetic"], [carriers[1], "strong"], [carriers[2], "weak"], [carriers[3], "Higgs"]],
  }),
  charge: ({ steps, bar }) => ({
    line: (code) => [bar, ...steps][third(kindOf(code).Q)],
    vertex: () => null,
    key: [[bar, "no charge"], [steps[0], "⅓"], [steps[1], "⅔"], [steps[2], "1 (an electron's)"]],
  }),
  generation: ({ matter }) => ({
    line: (code) => matter[GENERATION[kindOf(code).id]] ?? null,
    vertex: () => null,
    key: [[matter[0], "first generation"], [matter[1], "second"], [matter[2], "third"]],
  }),
};
const known = new WeakMap();
/** A style with the colours of a scheme in it, as `hue`. The pictures take a `theme` as before, and those that know of `hue` use it. */
export function tinted(theme, scheme) {
  if (!made[scheme]) return theme;
  if (!known.has(theme)) known.set(theme, {});
  return (known.get(theme)[scheme] ??= Object.freeze({ ...theme, hue: made[scheme](theme) }));
}
const full = (theme, colour) => theme.hue && (colour === theme.ink || colour === theme.strong);
/** The colour of a line that would be drawn in `colour`. What is drawn faint, because it does not count, stays as it is. */
export const lineIn = (theme, colour, code) => (code && full(theme, colour) ? theme.hue.line(code) ?? colour : colour);
/** The same for a line that can be any of several: a colour only if all of them have the same one. */
export const lineOf = (theme, colour, codes) => {
  const [first, ...others] = new Set(codes.map((code) => lineIn(theme, colour, code)));
  return others.length ? colour : first;
};
export const vertexIn = (theme, colour, id) => (id && full(theme, colour) ? theme.hue.vertex(id) ?? colour : colour);
/** The colour of a term of the Lagrangian: a free field has that of its line, and what meets that of its vertex. */
export const termIn = (theme, colour, id) => (/^[AgWZH]$/.test(id) ? lineIn(theme, colour, id === "W" ? "W+" : id) : id === "f" ? colour : vertexIn(theme, colour, id));

// --- the key --------------------------------------------------------------------------------------------------------------------
const ROW = 17;
/** The key in rows no wider than `wide`: [[colour, words, x, row], …]. The words are taken as wide as they can get, so that a still and a page agree. */
function rowsOf({ hue }, wide) {
  let [x, row] = [0, 0];
  return hue.key.map(([colour, name]) => {
    const w = 38 + 6.3 * name.length;
    if (x && x + w > wide) [x, row] = [0, row + 1];
    x += w;
    return [colour, name, x - w, row];
  });
}
/** How much height the key takes under a picture. */
export const keyHigh = (scheme, w) => (KEYS[scheme] ? ROW * (rowsOf({ hue: { key: KEYS[scheme] } }, w - 16).at(-1)[3] + 1) + 6 : 0);
const none = { matter: [], carriers: [], steps: [] };
const KEYS = Object.fromEntries(Object.entries(made).map(([name, make]) => [name, make(none).key]));
export function drawHues(c, [x, y, w], theme) {
  c.font = `11.5px ${SANS}`;
  c.textAlign = "left";
  for (const [colour, name, at, row] of rowsOf(theme, w - 16)) {
    const mid = y + ROW * (row + 0.5);
    polyline(c, [[x + 8 + at, mid], [x + 24 + at, mid]], colour, 3);
    c.fillStyle = theme.soft;
    c.fillText(name, x + 30 + at, mid + 4);
  }
}
