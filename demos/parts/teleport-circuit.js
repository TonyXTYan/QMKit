// The circuit that teleports a cat, one row for each of its qubits and read from left to right, and the log of what was measured.
// It draws a frame of `Shipping` in teleport-cat.js, and holds nothing itself.

import { SANS, disc, polyline } from "../kit/draw.js";
import { bound } from "./teleport-steps.js";

/**
 * The steps of a drawn run in one batch, as shares of it: the first qubit measured and the last, the first bits set out and the last arrive, and the first
 * qubit put right and the last. The qubits follow each other in every step, so that each change can be seen.
 */
export const STEPS = { ask: 0.09, done: 0.37, send: 0.39, turn: 0.61, there: 0.91 };
const FLIGHT = 0.09; // how long two bits are on their way
/** The digit of a pixel's row or column that a qubit stands for, by what it is worth. */
export const digit = (q, qubits) => (q < qubits / 2 ? `row ${2 ** (qubits / 2 - 1 - q)}` : `column ${2 ** (qubits - 1 - q)}`);

const MONO = "ui-monospace, SFMono-Regular, Menlo, Consolas, monospace";
/** The same for one qubit after another, as shares of its turn: its bits set out, they arrive, and it is put right. The turns fill the run from `ask` to `end`. */
const TURN = { send: 0.3, turn: 0.68, end: 0.92 };
/**
 * How far each qubit has come at the share `s` of a run, in the order in which they go: `asked`, measured; `sent`, how far its bits are on their way, 0 to 1;
 * `told`, they have arrived; `mended`, put right; and `busy` for the one that something is done to. `single` sends one after another, and else all go
 * through each step before the next begins.
 */
export function rowsAt(s, qubits, { single, cut }) {
  const row = (asked, way, mended, busy) => ({ asked, sent: Math.min(Math.max(way, 0), 1), told: asked && way >= 1 && !cut, mended: mended && !cut, busy });
  if (single) {
    const each = (TURN.end - STEPS.ask) / qubits;
    return Array.from({ length: qubits }, (_, k) => {
      const u = (s - STEPS.ask) / each - k;
      return row(u >= 0, (u - TURN.send) / (TURN.turn - TURN.send), u >= TURN.turn, u >= 0 && u < 1);
    });
  }
  const along = (from, to) => Math.min(Math.max(Math.floor(((s - from) / (to - from)) * qubits + 1e-9), 0), qubits);
  const gone = s < STEPS.ask ? 0 : Math.min(qubits, along(STEPS.ask, STEPS.done) + 1);
  const right = cut || s < STEPS.turn ? 0 : Math.min(qubits, along(STEPS.turn, STEPS.there) + 1);
  const later = (STEPS.turn - STEPS.send - FLIGHT) / Math.max(1, qubits - 1);
  return Array.from({ length: qubits }, (_, k) => row(k < gone, (s - STEPS.send - k * later) / FLIGHT + 1e-9, k < right, (k === gone - 1 && s < STEPS.done) || (k === right - 1 && s < STEPS.there)));
}

export const BITS = ["00", "01", "10", "11"];
const FIX = ["–", "Z", "X", "Y"]; // half a turn about that axis, or nothing
const ROOM = 24; // from this height of a row on, all gates are drawn, and below it a box stands for Alice's

function box(c, theme, [x, y, w, h], text, { on = true, dashed = false, font }) {
  c.fillStyle = theme.paper;
  c.fillRect(x - w / 2, y - h / 2, w, h);
  c.setLineDash(dashed ? [2, 3] : []);
  c.strokeStyle = on ? theme.strong : theme.rule;
  c.lineWidth = 1.2;
  c.strokeRect(x - w / 2, y - h / 2, w, h);
  c.setLineDash([]);
  if (!text) return;
  c.font = font;
  c.fillStyle = on ? theme.ink : theme.soft;
  c.textAlign = "center";
  c.fillText(text, x, y + 0.5);
}

/**
 * The circuit in the box [x, y, w, h]: wires go straight from Alice's square on the left into Bob's on the right. A thin line is a qubit, a wave the pair that
 * it is half of, and a double line two ordinary bits.
 */
export function drawCircuit(c, theme, frame, [x, y, w, h], { cut }) {
  const { fast, qubits, order, quality, rows, log } = frame;
  const { answers, lost, tries } = fast && log.length ? log[0] : frame;
  const blank = fast && !log.length;
  const row = h / qubits;
  const full = row >= ROOM && w >= 270;
  const size = Math.max(9, Math.min(13, row * (full ? 0.42 : 0.8)));
  const font = `${size}px ${MONO}`;
  const named = w < 240 ? 0 : tries.some((n) => n > 1) ? 84 : 72;
  const high = full ? row * 0.42 : Math.min(row - 2, 20);
  const wide = Math.max(size * 1.7, 18);
  const end = x + w;
  const start = x + named;
  const measure = start + (full ? 66 + wide / 2 : 10 + wide / 2);
  const fix = end - 10 - wide / 2;
  c.textBaseline = "middle";
  const busy = fast ? -1 : rows.findLastIndex((it) => it.busy); // the row that something is done to
  if (busy >= 0) {
    c.fillStyle = theme.well;
    c.fillRect(x, y + busy * row, w, row);
  }
  order.forEach((q, k) => {
    const mid = y + (k + 0.5) * row;
    const off = full ? row * 0.31 : 0; // the cat's qubit runs above, Alice's half of the pair in the middle and Bob's half below
    const [top, low] = [mid - off, mid + off];
    const over = !blank;
    const { asked, sent, told: known, mended } = fast ? { asked: over, sent: +over, told: over && !cut, mended: over && !cut } : rows[k];
    const missing = lost[q] && !blank;
    const now = k === busy;
    if (named) {
      c.font = `${Math.min(12, size + 1)}px ${SANS}`;
      c.fillStyle = now ? theme.ink : theme.soft;
      c.textAlign = "left";
      c.fillText(`${digit(q, qubits)}${tries[q] > 1 && !blank ? ` ×${tries[q]}` : ""}`, x + 3, full ? top : mid);
    }
    // The cat's qubit, up to where it is measured.
    polyline(c, [[named ? start - 6 : x, top], [measure, top]], asked ? theme.rule : theme.strong, 1.3);
    // The pair. A wave is an entangled one, dashes are one that is too worn, and a cross is one that never arrived.
    const wavy = bound(quality);
    const pair = theme.veil(asked ? 0.25 : 0.35 + 0.5 * quality);
    const from = full ? start + 6 : measure + wide / 2;
    const to = fix - wide / 2;
    const stop = missing ? from + (to - from) * 0.45 : to;
    if (full) {
      polyline(c, Array.from({ length: 21 }, (_, i) => [from - 5 * Math.sin((Math.PI * i) / 20), mid + (off * i) / 20]), pair, 1.3);
      polyline(c, [[from, mid], [measure, mid]], pair, 1.3);
    }
    if (full || !asked || missing) {
      const flat = full && asked;
      polyline(c, Array.from({ length: 61 }, (_, i) => {
        const a = i / 60;
        return [from + a * (stop - from), low + (wavy && !flat ? Math.min(2.4, row * 0.14) * Math.sin(2 * Math.PI * a * Math.round((stop - from) / 13)) : 0)];
      }), full && mended && !missing ? theme.strong : pair, 1.3, wavy || flat ? [] : [3, 4]);
    }
    if (missing) {
      const r = Math.min(4, row * 0.25);
      for (const d of [r, -r]) polyline(c, [[stop + 3 - r, low - d], [stop + 3 + r, low + d]], theme.strong, 1.6);
      if (!asked || full) polyline(c, [[stop + 12, low], [to, low]], theme.rule, 1.2, [2, 4]);
    }
    if (full) {
      const [cnot, h1] = [start + 26, start + 50];
      const ink = asked ? theme.soft : theme.strong;
      const r = Math.min(4.5, row * 0.15);
      polyline(c, [[cnot, top], [cnot, mid + r]], ink, 1.2);
      disc(c, cnot, top, 2.4, ink);
      disc(c, cnot, mid, r, theme.paper, ink, 1.2);
      polyline(c, [[cnot - r, mid], [cnot + r, mid]], ink, 1.2);
      polyline(c, [[cnot, mid - r], [cnot, mid + r]], ink, 1.2);
      box(c, theme, [h1, top, Math.min(15, row * 0.5), Math.min(15, row * 0.44)], "H", { on: !asked, font: `${Math.min(11, size - 1)}px ${SANS}` });
    }
    // The two ordinary bits, from her measurement to his half turn.
    const wire = full ? mid - off / 2 : mid;
    const far = cut ? Math.min(sent, 0.5) : sent;
    if (asked) {
      const reach = measure + wide / 2 + far * (fix - (full ? 0 : wide / 2) - measure - wide / 2);
      const under = !full && missing ? 0 : 1; // where there is one line for both, the cross stays
      if (far > 0 && under) for (const d of [-1.5, 1.5]) polyline(c, full && far === 1 && !cut ? [[measure + wide / 2, wire + d], [fix + d, wire + d], [fix + d, low]] : [[measure + wide / 2, wire + d], [reach, wire + d]], theme.soft, 1);
      if (far > 0 && far < 1 && under) {
        c.font = font;
        c.fillStyle = theme.paper;
        c.fillRect(reach - wide / 2, wire - size * 0.6, wide, size * 1.2);
        c.fillStyle = theme.ink;
        c.textAlign = "center";
        c.fillText(cut && sent >= 0.5 ? "×" : BITS[answers[q]], reach, wire + 0.5);
      }
    }
    box(c, theme, [measure, full ? (top + mid) / 2 : mid, wide, full ? off + high * 0.75 : high], asked ? BITS[answers[q]] : "", { on: asked, font });
    // Bob's half turn, and his qubit on its way into the picture.
    polyline(c, [[fix + wide / 2, low], [end, low]], mended && !missing ? theme.strong : theme.rule, 1.3, missing ? [2, 4] : []);
    box(c, theme, [fix, low, wide, full ? row * 0.52 : high], missing ? "?" : known ? FIX[answers[q]] : "", { on: mended && !missing, dashed: missing || !known, font });
  });
}

/** How many runs fit into a log of the height `h`. */
export const linesFor = (h) => Math.max(0, Math.min(8, Math.floor((h - 20) / 17)));
/** The log in the box [x, y, w]: the number of a run, Alice's answers qubit by qubit as the circuit has them from the top, and the pixel that Bob's look found. */
export function drawLog(c, theme, frame, [x, y, w], { lines, small }) {
  const { fast, qubits, order, gone, runs, noted, log } = frame;
  const size = small ? 10 : 12;
  const first = small ? 38 : 62;
  const last = small ? 46 : 132;
  const pitch = Math.min(small ? 22 : 30, (w - first - last) / qubits);
  const left = x + (w - first - last - qubits * pitch) / 2;
  c.textBaseline = "middle";
  c.textAlign = "left";
  c.font = `${small ? 11 : 12}px ${SANS}`;
  c.fillStyle = theme.soft;
  const what = small ? "Alice's bits, and the pixel that Bob finds" : "The log: Alice's two bits for each qubit, in the order of the circuit, and the pixel that Bob's look finds";
  c.fillText(fast && noted > 1 && !small ? `${what}. Every ${noted.toLocaleString("en-AU")}th run` : what, left, y + 7);
  const all = [...(fast ? [] : [{ run: runs + 1, answers: frame.answers, lost: frame.lost, upto: gone }]), ...log].slice(0, lines);
  all.forEach(({ run, answers, lost, at, upto = qubits }, i) => {
    const v = y + 26 + 17 * i;
    c.font = `${size}px ${MONO}`;
    c.fillStyle = theme.soft;
    c.textAlign = "right";
    c.fillText(String(run), left + first - 12, v);
    c.textAlign = "center";
    order.forEach((q, k) => {
      c.fillStyle = k >= upto || lost[q] ? theme.soft : theme.ink;
      c.fillText(k >= upto ? "··" : lost[q] ? "××" : BITS[answers[q]], left + first + (k + 0.5) * pitch, v);
    });
    if (!at) return;
    c.textAlign = "left";
    c.fillStyle = theme.ink;
    c.fillText(small ? `${at[0]},${at[1]}` : `row ${at[0]}, column ${at[1]}`, left + first + qubits * pitch + 8, v);
  });
}
