// A quantum eraser, one simulated pair at a time: every signal photon on the screen, and below it the same dots sorted by what
// their partners answered. The colour of a sorted dot is the phase between the two paths that its partner's answer picks out, and it
// fades to grey where the answer says nothing about the phase.

import { css, phaseColour } from "./kit/colour.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { count, disc, glow, polyline, signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { ERASER, EraserRun, WAITING } from "./parts/sim.js";

const FLIGHT = 0.7; // seconds a drawn pair takes
const APART = 0.95; // seconds from one drawn pair to the next
const DOTS = 12000; // pairs drawn as dots; the rest are only counted

const reads = (turn) => turn === 0 || turn === 90;
const later = (p) => p.when === "later";
const setPace = (run, { rate }) => Object.assign(run, { every: Math.max(1, Math.ceil(rate * APART)) });

export default define({
  name: "eraser",
  title: "Quantum eraser",
  line: "Sort the same dots by what their partners answered, and fringes appear.",
  thumb: { from: 30, to: 4000, log: true, hold: 1, width: 560 },
  shape: "tall",
  params: {
    turn: range("Partner's polariser", [0, 90, 1], 45, { text: (v) => `${Math.round(v)}°, ${reads(v) ? "reads the path" : v === 45 ? "erases the path" : "a bit of each"}` }),
    when: choice("Measure the partner", [["now", "At once"], ["later", "Later, when I say"]], "now"),
    rate: choice("Pairs each second", [[3, "3"], [200, "200"], [5000, "5,000"]], 200),
    phase: range("Phase the partner is asked about", [0, 360, 5], 0, { text: (v) => `${Math.round(v)}°`, note: "One of the partner's two answers stands for both slits at once with this phase between them, the other for the opposite one. At 180° the two piles have changed places, and the row of all dots looks as before." }),
    coherence: range("Entanglement of the pair", [0, 100, 1], 100, { text: (v) => `${Math.round(v)}%`, note: "How much of what the pair shares is quantum. At 50% the sorted dots have fringes of half the contrast, and at 0% none, though the partner can still name the slit every time." }),
    separation: range("Slit separation", [0.25, 0.6, 0.01], 0.4, { text: (v) => `${v.toFixed(2)} mm` }),
    slit: range("Width of each slit", [0.05, 0.2, 0.01], ERASER.width, { advanced: true, text: (v) => `${v.toFixed(2)} mm`, note: "Narrower slits spread the light more widely over the screen." }),
    light: range("Wavelength", [400, 1000, 10], 1e6 * ERASER.wavelength, { advanced: true, text: (v) => `${Math.round(v)} nm` }),
    distance: range("Distance to the screen", [500, 1500, 50], ERASER.distance, { advanced: true, text: (v) => `${(v / 1000).toFixed(2)} m` }),
  },
  clock: { unit: "pairs", step: 1, pace: (p) => p.rate },
  still: 3000,
  simulate: (p, { random }) => {
    const run = new EraserRun({ ...p, coherence: p.coherence / 100, later: later(p) }, { random });
    run.set = (now, changed) => {
      setPace(run, now);
      const asked = changed.filter((k) => k !== "rate");
      // Another question: the dots whose partners wait stay where they are. Pairs already answered are spent, so it is a new count.
      if (asked.some((k) => k !== "turn" && k !== "phase") || (asked.length && !later(now))) return false;
      if (asked.length) run.ask(now.turn, now.phase);
      return true;
    };
    return setPace(run, p);
  },
  readings: ({ n, waiting, visibility, distinguishability, contrast }) => ({ n, waiting, visibility, distinguishability, sorted: contrast.sorted.value, all: contrast.all.value }),
  buttons: [{ label: "Measure the partners", act: "measure", when: later, off: ({ waiting }) => waiting === 0 }],
  pictures: {
    stage: canvas(draw, {
      label: "Dots of signal photons along a screen behind two slits. All of them together make one wide band. Sorted by their partners' answers, the same dots make two piles, with fringes in one where the other has gaps.",
    }),
    chart: canvas(bound, { label: "Fringe contrast against how well the partner's answer names the slit, with the quarter circle they cannot pass" }),
  },
  words: [
    "Photons are made in pairs. One of each pair, the signal, passes two slits and lands on the screen. Its partner's polarisation holds a record of the slit, and with that record in existence the screen shows no fringes.",
    STORY,
    "The top row looks the same whatever you ask the partners, early or late, so nothing is sent to the screen or back in time.",
  ],
  tell: ({ n, waiting, full, contrast: { sorted, all }, visibility, distinguishability }, p) => {
    const share = (v) => `${signed(Math.abs(v) < 0.0005 ? 0 : 100 * v, 1)}%`;
    const enough = n - waiting >= 50;
    return {
      story: p.coherence === 0
        ? "These pairs share the path and nothing more, like two copies of one note. You can read a copy, but no question put to it brings fringes back."
        : later(p)
          ? "The dots are already on the screen while their partners wait. Pick a polariser angle, then measure the partners. No dot moves. Your choice only decides how they sort."
          : reads(p.turn)
            ? "At this angle the partner's answer names the slit, and neither pile of dots has fringes."
            : p.turn === 45
              ? "At this angle the partner's answer says nothing about the slit, only about the phase between the two paths. Sorted by it, the same dots make fringes in one pile and the opposite fringes in the other."
              : "At this angle the answer says a little about the slit and a little about the phase. The surer the slit, the fainter the fringes.",
      figure: [enough ? `${Math.round(100 * Math.min(Math.max(sorted.value, 0), 1))}%` : "–", `fringe contrast in the sorted dots${enough ? ` ± ${(100 * sorted.error).toFixed(1)}%` : ""}`],
      key: "$V$ is the fringe contrast and $D$ is how well the answer names the slit. No setting gets past the arc. Ring: computed. Dot: measured.",
      rows: [
        ["Contrast in all the dots together", n >= 50 ? `${share(all.value)} ± ${(100 * all.error).toFixed(1)}%` : "too few dots yet"],
        ["Contrast expected when sorted", share(visibility)],
        ["Answer names the right slit", share((1 + distinguishability) / 2)],
        ["Pairs so far", count(n)],
        ["Partners still waiting", `${count(waiting)}${full ? ", no room for more" : ""}`],
      ],
    };
  },
  leavesOut: "The light has a single colour, the detectors miss nothing and no pair is lost. A real experiment has to pick its pairs out from clicks that came together by chance.",
  notes: [
    ["The order of things", "The code draws where each signal lands before it looks at the partner's setting, and the partner's answer afterwards, given that place. The results are exactly those of quantum mechanics, so the fringes need no message to the screen."],
    ["The setting", "Light of 810 nm, slits 0.1 mm wide and a screen 1 m away, with ideal detectors. A dot's height in its row means nothing. All three rows share one scale. When you turn the polariser, pairs already measured are dropped, because a partner can only be measured once."],
    ["Colour and entanglement", "A sorted dot's colour is the phase between the two paths that the answer picks out, faded towards grey as $V$ falls. Entanglement is the concurrence of the pair, its coherence between the two paths. At 0% only the record of the path is left."],
  ],
});

/** The colours of the two sorted piles. */
const colours = ({ phase, visibility }, theme) => {
  const grey = theme.light ? 0.25 : 0.58;
  const strength = theme.light ? 0.8 : 1;
  return [0, Math.PI].map((more) => css(phaseColour(Math.cos(phase + more), Math.sin(phase + more)).map((v) => grey + (strength * v - grey) * visibility)));
};

/** Draws the dots from number `from` on. `pens` has a context for each row, which gives it from 0 to `wide` and from 0 to `tall`. */
function dots({ x, answer, kept }, from, pens, [wide, tall], size) {
  const to = Math.min(kept, DOTS);
  for (let i = from; i < to; i++) {
    const across = ((x[i] + ERASER.reach) / (2 * ERASER.reach)) * wide - size / 2;
    const up = ((i * 0.6180339887) % 1) * (tall - size); // spread up the band, which means nothing
    pens[0](across, up, size);
    if (answer[i] !== WAITING) pens[1 + answer[i]](across, up, size);
  }
  return to;
}

function draw(c, state) {
  const { frame, params, t, theme, w, h, keep, still, room, ratio } = state;
  const { n, waiting, answered, counts, points, curves, latest } = frame;
  const { turn, separation, rate } = params;
  c.textBaseline = "middle";
  const small = w < 620;
  const gutter = small ? 16 : Math.min(48, 0.04 * w);
  const strip = small ? Math.min(118, 0.34 * h) : Math.min(150, 0.22 * h);
  const left = small ? gutter : gutter + 150;
  const right = w - gutter;
  const gap = small ? 22 : 12;
  const height = (h - strip - 20 - room - 2 * gap) / 3;
  const rows = [0, 1, 2].map((i) => {
    const top = strip + i * (height + gap);
    return { top, bottom: top + height, split: top + 0.42 * height }; // dots above the split, bars below it
  });
  const colour = colours(frame, theme);
  const ink = [theme.grain, ...colour];

  // The apparatus: the partner's polariser on the left, the pair's source, and on the right the slits and the screen seen from above.
  const beam = small ? 38 : strip * 0.42;
  const dial = small ? 28 : Math.min(strip * 0.3, 38);
  const dialX = gutter + dial + 2;
  const source = left + (right - left) * (small ? 0.42 : 0.36);
  const wall = right - (small ? 92 : 170);
  const screen = right - 4;
  const half = Math.max(9, separation * 34);
  polyline(c, [[dialX + dial, beam], [wall, beam]], theme.line, 1);
  for (const s of [-1, 1]) polyline(c, [[source, beam], [wall, beam + (s * half) / 2], [screen, beam]], theme.line, 1);
  for (const [y0, y1] of [[-dial, -half / 2 - 3], [-half / 2 + 3, half / 2 - 3], [half / 2 + 3, dial]]) {
    polyline(c, [[wall, beam + y0], [wall, beam + y1]], theme.soft, 3);
  }
  polyline(c, [[screen, beam - dial], [screen, beam + dial]], theme.ink, 2);
  glow(c, source, beam, 20, theme);
  disc(c, dialX, beam, dial, theme.well, theme.rule);
  const [dx, dy] = [Math.sin((turn * Math.PI) / 180) * dial * 0.8, Math.cos((turn * Math.PI) / 180) * dial * 0.8];
  polyline(c, [[dialX - dx, beam + dy], [dialX + dx, beam - dy]], theme.strong, 2.5);
  c.fillStyle = theme.soft;
  const caption = beam + dial + 14;
  c.textAlign = "left";
  c.fillText(later(params) && waiting ? `${count(waiting)} partners wait` : "partner's polariser", gutter, caption);
  c.textAlign = "center";
  c.fillText("source", source, caption);
  c.textAlign = "right";
  c.fillText(small ? "slits, 16 mm of screen" : "slits and screen", right, caption);
  const age = (pair) => (still ? Infinity : (t - pair.n) / rate);
  const flying = latest.findLast((pair) => age(pair) < FLIGHT + 0.25);
  if (flying && age(flying) < FLIGHT) {
    const s = age(flying) / FLIGHT;
    const photon = (x, y) => disc(c, x, y, 4, theme.strong);
    // The signal goes by both slits. With a late question the partner stops short of the polariser.
    const gone = s * (screen - source);
    for (const side of [-1, 1]) {
      const y = gone < wall - source ? (gone / (wall - source)) * (side * half) / 2 : (1 - (gone - wall + source) / (screen - wall)) * (side * half) / 2;
      photon(source + gone, beam + y);
    }
    photon(source - s * (source - dialX - dial - (later(params) ? 16 : 0)), beam);
  }

  // Three rows of the same dots along the screen: all of them, and the two piles.
  const band = [right - left, rows[0].split - rows[0].top - 2];
  for (const { top, bottom } of rows) {
    c.fillStyle = theme.well;
    c.fillRect(left, top, right - left, bottom - top);
  }
  if (still) {
    c.globalAlpha = 0.75;
    dots(frame, 0, rows.map(({ top }, i) => (x, y, size) => {
      c.fillStyle = ink[i];
      c.fillRect(left + x, top + 2 + y, size, size);
    }), band, 1.5);
    c.globalAlpha = 1;
  } else layers(c, frame, keep, rows.map(({ top }) => [left, top + 2, ...band]), ink, ratio);
  const x = (mm) => left + ((mm + ERASER.reach) / (2 * ERASER.reach)) * (right - left);
  const highest = Math.max(...counts[0], ...curves[0], 4) * 1.04;
  const names = ["Every signal photon", reads(turn) ? "Partner says one slit" : "Partner answers +", reads(turn) ? "Partner says the other" : "Partner answers −"];
  rows.forEach(({ top, bottom, split }, i) => {
    const under = split + 4;
    const y = (v) => Math.max(bottom - (v / highest) * (bottom - under), under);
    const step = (right - left) / ERASER.bins;
    c.globalAlpha = 0.55;
    c.fillStyle = i === 0 ? theme.bar : colour[i - 1];
    counts[i].forEach((n, b) => c.fillRect(left + b * step + 0.5, y(n), step - 1, bottom - y(n)));
    c.globalAlpha = 1;
    polyline(c, Array.from(points, (p, k) => [x(p), y(curves[i][k])]), theme.strong, 1.5);
    polyline(c, [[left, bottom], [right, bottom]], theme.rule, 1);
    const total = count(i === 0 ? n : answered[i - 1]);
    c.fillStyle = theme.ink;
    c.textAlign = "left";
    c.fillText(names[i], small ? left : gutter, small ? top - 10 : (top + bottom) / 2 - 9);
    c.fillStyle = theme.soft;
    c.textAlign = small ? "right" : "left";
    c.fillText(total, small ? right : gutter, small ? top - 10 : (top + bottom) / 2 + 9);
  });
  c.textAlign = "right";
  if (!small) c.fillText("16 mm of screen", right, rows[2].bottom + 14); // on a phone the buttons reach that far
  if (flying && age(flying) >= FLIGHT) {
    const mark = ({ top, split }) => disc(c, x(flying.x), (top + split) / 2, 6, null, theme.strong, 2);
    mark(rows[0]);
    if (flying.answer !== WAITING) mark(rows[1 + flying.answer]);
  }
}

/** On a page, dots stay where they land, so each is drawn once, on a layer of its row's own. */
function layers(c, frame, keep, places, ink, ratio) {
  const [wide, tall] = places[0].slice(2).map((v) => Math.max(1, Math.round(v * ratio)));
  const key = [wide, tall, frame.asked, ...ink].join();
  if (keep.key !== key || keep.x !== frame.x) { // another size, theme or question, or another run: start again
    if (!keep.rows) keep.rows = places.map(() => document.createElement("canvas"));
    for (const layer of keep.rows) Object.assign(layer, { width: wide, height: tall }); // which also wipes it
    Object.assign(keep, { key, x: frame.x, drawn: 0 });
  }
  const pens = keep.rows.map((layer, i) => {
    const pen = layer.getContext("2d");
    pen.fillStyle = ink[i];
    pen.globalAlpha = 0.75;
    return (x, y, size) => pen.fillRect(x, y, size, size);
  });
  keep.drawn = dots(frame, keep.drawn, pens, [wide, tall], Math.max(1.5, 1.8 * ratio));
  keep.rows.forEach((layer, i) => c.drawImage(layer, ...places[i]));
}

/** What the answer tells of the slit against what it leaves of the fringes, inside the quarter circle that bounds them. */
function bound(c, { frame: { n, waiting, contrast: { sorted }, visibility, distinguishability }, theme, w, h }) {
  const size = h - 30; // leaves room for the ring at the top
  const [ox, oy] = [Math.min(38, w * 0.12), h - 20];
  c.fillStyle = theme.veil(0.06);
  c.beginPath();
  c.moveTo(ox, oy);
  c.arc(ox, oy, size, -Math.PI / 2, 0);
  c.closePath();
  c.fill();
  polyline(c, Array.from({ length: 61 }, (_, i) => [ox + size * Math.sin((i * Math.PI) / 120), oy - size * Math.cos((i * Math.PI) / 120)]), theme.soft, 1.5);
  polyline(c, [[ox, oy - size], [ox, oy], [ox + size, oy]], theme.rule, 1);
  const [px, py] = [ox + size * distinguishability, oy - size * visibility];
  disc(c, px, py, 7, null, theme.soft);
  if (n - waiting >= 50) {
    const v = Math.max(sorted.value, 0);
    polyline(c, [[px, oy - size * Math.min(v + sorted.error, 1.05)], [px, oy - size * Math.max(v - sorted.error, 0)]], theme.strong, 2);
    disc(c, px, oy - size * v, 3.5, theme.strong);
  }
  c.textBaseline = "middle";
  c.fillStyle = theme.soft;
  c.textAlign = "center";
  c.fillText("D", ox + size, oy + 11);
  c.textAlign = "right";
  c.fillText("V", ox - 14, oy - size + 5);
  c.textAlign = "left";
  c.fillStyle = theme.ink;
  c.fillText(`V² + D² = ${(visibility ** 2 + distinguishability ** 2).toFixed(2)}`, ox + size + 24, oy - size / 2);
}
