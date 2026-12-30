// What the thumbnail of the lab with Feynman diagrams shows: the lab at its simplest reaction, and then how complicated diagrams get. All of them are drawn as in the lab, out of its
// own vertices. tools/thumbs.mjs plays the scenes one after the other, each over the end of the one before.

import { lineIn, tinted } from "../../demos/parts/diagram-colours.js";
import { drawBoard, geometry } from "../../demos/parts/diagram-picture.js";
import { solve } from "../../demos/parts/feynman-sandbox.js";
import { TALL, laid, large, packed } from "../../demos/parts/loops-view.js";
import { diagrams } from "../../demos/parts/loops.js";
import { anti, vertexOf } from "../../demos/parts/standard-model.js";
import { words } from "../../demos/parts/standard-model-view.js";

const COLOURS = "particles"; // one of the lab's own colour schemes

/**
 * A diagram by hand. `ends` are the outer lines, { name: [particle, out, height] }, `vertices` { name: [kind, x, y] }, and `lines` run [from, to, particle, bend]. It stops at a line that
 * its vertices don't allow.
 */
function diagram(ends, vertices, lines) {
  const free = {}; // the places left at each vertex
  const enters = Object.fromEntries(Object.keys(vertices).map((v) => [v, lines.flatMap(([from, to, code]) => [...(to === v ? [code] : []), ...(from === v ? [anti(code)] : [])])]));
  for (const [v, [kind]] of Object.entries(vertices)) {
    const line = vertexOf(kind).lines.find((l) => [...l].sort().join() === [...enters[v]].sort().join());
    if (!line) throw new Error(`${kind} does not join ${enters[v].join(" ")}`);
    free[v] = line.map((code, i) => [code, i]);
  }
  const take = (v, code) => (ends[v] ? [v, 0] : [v, free[v].splice(free[v].findIndex(([c]) => c === code), 1)[0][1]]);
  const pins = {};
  for (const [v, places] of Object.entries(free)) for (const [code, i] of places) pins[`${v}:${i}`] = code;
  const board = {
    ports: Object.entries(ends).map(([id, [code, out]]) => ({ id, code, out })), vertices: Object.entries(vertices).map(([id, [kind, x, y]]) => ({ id, kind, x, y })),
    joins: lines.map(([from, to, code]) => [take(from, anti(code)), take(to, code)]), pins, bends: lines.map((l) => l[3] ?? 0),
  };
  if (!solve(board)) throw new Error("the lines don't fit together");
  return { board, places: Object.fromEntries(Object.entries(ends).map(([id, [, out, y]]) => [id, [out ? 1 : 0, y]])) };
}

/** Two gluons make a Higgs by way of a ring of top quarks, and it turns into light by way of a ring of W: how it was found. */
const FOUND = diagram(
  { g1: ["g", false, 0.2], g2: ["g", false, 0.8], a1: ["A", true, 0.2], a2: ["A", true, 0.8] },
  { t1: ["ffg", 0.24, 0.24], t2: ["ffg", 0.24, 0.76], t3: ["ffH", 0.42, 0.5], w1: ["WWH", 0.58, 0.5], w2: ["WWA", 0.76, 0.24], w3: ["WWA", 0.76, 0.76] },
  [["g1", "t1", "g"], ["g2", "t2", "g"], ["t1", "t3", "t"], ["t3", "t2", "t"], ["t2", "t1", "t"], ["t3", "w1", "H"], ["w1", "w2", "W+"], ["w2", "w3", "W+"], ["w3", "w1", "W+"], ["w2", "a1", "A"], ["w3", "a2", "A"]],
);
/** Two gluons make two top quarks and a Higgs, and all that these fall apart into. */
const MANY = diagram(
  {
    g1: ["g", false, 0.2], g2: ["g", false, 0.8], b: ["b", true, 0.06], p: ["e~", true, 0.17], n: ["ve", true, 0.28], m1: ["m", true, 0.39], m2: ["m~", true, 0.47], e1: ["e", true, 0.55], e2: ["e~", true, 0.63],
    n2: ["vm~", true, 0.73], m: ["m", true, 0.84], b2: ["b~", true, 0.95],
  },
  {
    v1: ["ffg", 0.17, 0.2], v2: ["ffg", 0.17, 0.8], v3: ["ffH", 0.17, 0.5], v4: ["ffW", 0.42, 0.13], v5: ["ffW", 0.42, 0.87], v6: ["ffW", 0.7, 0.215], v7: ["ffW", 0.7, 0.785],
    v8: ["ZZH", 0.45, 0.5], v9: ["ffZ", 0.72, 0.43], v10: ["ffZ", 0.72, 0.58],
  },
  [
    ["g1", "v1", "g"], ["g2", "v2", "g"], ["v2", "v3", "t"], ["v3", "v1", "t"], ["v1", "v4", "t"], ["v5", "v2", "t"], ["v3", "v8", "H"], ["v4", "b", "b"], ["v4", "v6", "W+"], ["v6", "p", "e~"], ["v6", "n", "ve"],
    ["v5", "b2", "b~"], ["v5", "v7", "W-"], ["v7", "m", "m"], ["v7", "n2", "vm~"], ["v8", "v9", "Z"], ["v8", "v10", "Z"], ["v9", "m1", "m"], ["v9", "m2", "m~"], ["v10", "e1", "e"], ["v10", "e2", "e~"],
  ],
);

const ease = (s) => { const u = Math.min(Math.max(s, 0), 1); return u * u * (3 - 2 * u); };
/** From left to right, as time goes in a diagram. */
function unveiled(c, w, h, s, paint) {
  c.save();
  c.beginPath();
  c.rect(0, 0, w * ease(s), h);
  c.clip();
  paint();
  c.restore();
}
const told = ({ board, places }, { size = 1, seconds, comes = 0.9 }) => ({
  seconds, width: 400,
  draw(c, t, { w, h, theme }) {
    const geo = geometry(board, [6, 8, w - 12, h - 16], { size, places });
    unveiled(c, w, h, t / comes, () => drawBoard(c, geo, theme, { phase: 0.7 * t, inner: false }));
  },
});

const FIVE = diagrams(5);
/** One of those with five loops after the other, `each` seconds long. */
const loops = (picks, each) => ({
  seconds: picks.length * each, width: 400,
  draw(c, t, { w, h, theme }) {
    const i = Math.min(Math.floor(t / each), picks.length - 1);
    const it = FIVE[picks[i]];
    large(c, it, [8, 4, w - 16, h - 14], theme, { phase: 0.7 * t });
  },
});
/** The wall of all of them, which zooms out as they come up. It has no number on it: the lab takes any diagram that its vertices allow, not only these. */
const WALL = {
  seconds: 2.8, width: 640,
  draw(c, t, { w, h, theme }) {
    const all = FIVE.length;
    const s = Math.min(Math.floor(t * 20) / 20 / 1.7, 1); // twenty times a second, as each time makes the film larger
    const n = s < 1 ? Math.max(Math.round(all ** (s ** 0.9)), 1) : all;
    const grid = Math.min(all, Math.ceil(2.4 ** Math.ceil(Math.log(n) / Math.log(2.4))));
    const [cols, rows, each] = packed(grid, w - 8, h - 62);
    const [x, y] = [(w - cols * each) / 2, 4 + (h - 62 - rows * each * TALL) / 2];
    const place = (i) => [x + ((i % cols) + 0.03) * each, y + ((Math.floor(i / cols) + 1) * TALL - 0.02) * each, 0.94 * each];
    c.lineWidth = Math.max(Math.min(each / 45, 1.6), 0.35);
    c.beginPath();
    for (let i = 0; i < n; i++) {
      const [a, b, k] = place(i);
      for (const { path: [p, q, r] } of laid(FIVE[i]).photons) {
        c.moveTo(a + p[0] * k, b - p[1] * k);
        c.quadraticCurveTo(a + q[0] * k, b - q[1] * k, a + r[0] * k, b - r[1] * k);
      }
    }
    c.strokeStyle = lineIn(theme, theme.ink, "A");
    c.stroke();
    c.beginPath();
    for (let i = 0; i < n; i++) {
      const [a, b, k] = place(i);
      const { rings, spots } = laid(FIVE[i]);
      c.moveTo(a + 0.04 * k, b - spots[0][1] * k);
      c.lineTo(a + 0.96 * k, b - spots[0][1] * k);
      for (const [p, q, r] of rings) {
        c.moveTo(a + (p + r) * k, b - q * k);
        c.arc(a + p * k, b - q * k, r * k, 0, 2 * Math.PI);
      }
    }
    c.strokeStyle = lineIn(theme, theme.ink, "e");
    c.stroke();
    words(c, "Draw anything possible", w / 2, h - 16, theme.strong, { size: 38, bold: true, align: "center" });
  },
};

const scenes = [
  { params: { equation: "off", colours: COLOURS }, from: 0, to: 3.4, seconds: 2.6, width: 640 },
  told(FOUND, { seconds: 1.8 }), told(MANY, { seconds: 2.3, size: 0.72 }), loops([4688, 12520, 7680], 0.6), WALL,
];
export default {
  still: [2, 2], fade: 0.5, over: 0.25,
  scenes: scenes.map((it) => (it.draw ? { ...it, draw: (c, t, at) => it.draw(c, t, { ...at, theme: tinted(at.theme, COLOURS) }) } : it)),
};
