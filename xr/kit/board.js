// The board that stands below a scene inside the headset: what is going on, in words, and buttons to pinch. On the page the same words
// and buttons are ordinary HTML, from page.js.

import { SANS, SERIF } from "../../demos/kit/draw.js";
import { place, turnAbout } from "./math.js";

const DOTS = 1600; // pixels to a metre of a board
const INK = "#f1eff6";
const SOFT = "#b9b6c6";
/** Text of `size` metres in lines that fit `width` metres, from `y` down. Returns where the next line would go. `c` is in metres. */
export function wrap(c, text, [x, y], width, { size, font = SANS, colour = INK, weight = 400, gap = 1.35 }) {
  // A canvas cannot set type a few hundredths of a unit high, so it is set a thousand times larger and shrunk.
  c.save();
  c.scale(1e-3, 1e-3);
  c.font = `${weight} ${1e3 * size}px ${font}`;
  c.fillStyle = colour;
  c.textBaseline = "alphabetic";
  let line = "";
  const put = () => {
    c.fillText(line, 1e3 * x, 1e3 * (y + 0.78 * size));
    y += gap * size;
  };
  for (const word of text.split(" ")) {
    if (line && c.measureText(`${line} ${word}`).width > 1e3 * width) {
      put();
      line = word;
    } else line = line ? `${line} ${word}` : word;
  }
  if (line) put();
  c.restore();
  return y;
}
const box = (c, x, y, w, h, r) => {
  c.beginPath();
  c.roundRect(x, y, w, h, r);
};

const [WIDE, TALL] = [1, 0.4];
const EDGE = 0.03;
const ROW = 0.076;
const GAP = 0.014;
/** Where the buttons go: two rows along the bottom, in metres from the top left corner. */
function rects(buttons) {
  const across = Math.ceil(buttons.length / 2);
  const w = (WIDE - 2 * EDGE - (across - 1) * GAP) / across;
  return buttons.map((_, i) => [EDGE + (i % across) * (w + GAP), TALL - EDGE - 2 * ROW - GAP + Math.floor(i / across) * (ROW + GAP), w, ROW]);
}

/**
 * `at` is its middle, in metres from the middle of the scene. It leans back so that it faces eyes above it. `hot` holds what a controller
 * points at. Returns what to draw, and what can be pressed.
 */
export function board({ at, lean = 0.62, figure = [], story = "", hint = "", buttons, hot = new Set() }) {
  const model = place(at, turnAbout([1, 0, 0], -lean));
  const spots = rects(buttons);
  return {
    picture: {
      id: "board", board: model, size: [WIDE, TALL], pixels: [WIDE * DOTS, TALL * DOTS],
      key: JSON.stringify([figure, story, hint, [...hot], buttons.map((b) => [b.label, Boolean(b.on)]), globalThis.document?.fonts?.status]),
      draw(c, w) {
        c.scale(w / WIDE, w / WIDE);
        box(c, 0.001, 0.001, WIDE - 0.002, TALL - 0.002, 0.03);
        c.fillStyle = "rgb(10 9 14 / 0.82)";
        c.fill();
        c.lineWidth = 0.0015;
        c.strokeStyle = "#34323f";
        c.stroke();
        let y = EDGE;
        if (hint) y = wrap(c, hint, [EDGE, y], WIDE - 2 * EDGE, { size: 0.026, font: SERIF });
        else if (figure[0]) {
          c.save();
          c.scale(1e-3, 1e-3);
          c.font = `500 36px ${SERIF}`;
          const wide = c.measureText(figure[0]).width / 1e3;
          c.restore();
          wrap(c, figure[0], [EDGE, y - 0.004], WIDE, { size: 0.036, font: SERIF, weight: 500 });
          wrap(c, figure[1] ?? "", [EDGE + wide + 0.012, y + 0.007], WIDE, { size: 0.02, colour: SOFT });
          y += 0.042;
        }
        wrap(c, story, [EDGE, y + 0.004], WIDE - 2 * EDGE, { size: 0.0205, colour: SOFT });
        buttons.forEach((b, i) => {
          const [x, top, wide, high] = spots[i];
          box(c, x, top, wide, high, 0.014);
          c.fillStyle = b.on ? INK : hot.has(`button ${b.label}`) ? "#3a3747" : "#1b1922";
          c.fill();
          c.strokeStyle = "#5d5a6b";
          c.stroke();
          c.save();
          c.scale(1e-3, 1e-3);
          c.textAlign = "center";
          c.textBaseline = "middle";
          c.fillStyle = b.on ? "#000" : INK;
          c.font = `500 21px ${SANS}`;
          c.fillText(b.label, 1e3 * (x + wide / 2), 1e3 * (top + high / 2), 1e3 * (wide - 0.016));
          c.restore();
        });
      },
    },
    things: buttons.map((b, i) => {
      const [x, y, w, h] = spots[i];
      return { id: `button ${b.label}`, board: model, rect: [x - WIDE / 2, TALL / 2 - y - h, w, h], first: 2, tap: b.act };
    }),
  };
}

/** A few words that hang in the room and turn to face `head`. `size` is the height of the letters in metres. */
export function sign({ id, at, head, lines, wide = 0.22, shown = 1 }) {
  const tall = lines.reduce((s, l) => s + 1.3 * l.size, 0.006);
  const to = [head[0] - at[0], head[1] - at[1], head[2] - at[2]];
  const yaw = Math.atan2(to[0], to[2]);
  const pitch = Math.atan2(to[1], Math.hypot(to[0], to[2]));
  const [y, p] = [turnAbout([0, 1, 0], yaw), turnAbout([1, 0, 0], -pitch)];
  // y after p, written out: neither turns about z.
  const q = [y[3] * p[0], y[1] * p[3], -y[1] * p[0], y[3] * p[3]];
  return {
    id, shown, board: place(at, q), size: [wide, tall], pixels: [Math.round(wide * 1800), Math.round(tall * 1800)],
    key: JSON.stringify([lines, globalThis.document?.fonts?.status]),
    draw(c, w) {
      c.scale(w / wide, w / wide);
      c.textAlign = "center";
      let top = 0.003;
      for (const { text, size, serif, colour = INK } of lines) {
        c.save();
        c.scale(1e-3, 1e-3);
        c.font = `400 ${1e3 * size}px ${serif ? SERIF : SANS}`;
        c.fillStyle = colour;
        c.textBaseline = "alphabetic";
        c.fillText(text, 500 * wide, 1e3 * (top + 0.92 * size));
        c.restore();
        top += 1.3 * size;
      }
    },
  };
}
