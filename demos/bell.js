// A Bell test, one simulated pair at a time. In greys, because nothing here is a phase.

import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, SERIF, count, disc, glow, polyline, signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { sizeOf, word } from "./kit/words.js";
import { BELL, BellRun } from "./parts/sim.js";

const FLIGHT = 0.55; // seconds a drawn pair takes to reach its detectors
const DRAWN = 5; // pairs drawn each second at most; the rest are only counted

const quantum = (p) => p.source === "quantum";
const dial = (label, value) => range(label, [0, 180, 5], value, { text: (v) => `${Math.round(v)}°` });

/** A pair out of every so many is shown in flight, so that at most DRAWN are each second. */
const setPace = (run, { rate }) => Object.assign(run, { every: Math.max(1, Math.ceil(rate / DRAWN)) });

const ARMS = [["a", "a2"], ["b", "b2"]]; // the settings of each detector
/** Where the detectors stand, and how large they are. */
function plan({ w, h }) {
  const small = w < 620;
  const gutter = small ? 16 : Math.min(48, 0.04 * w);
  const dial = Math.min(h * 0.13, small ? 44 : 62);
  return { small, gutter, beam: h * (small ? 0.2 : 0.21), dial, ends: [gutter + dial + 6, w - gutter - dial - 6] };
}
/** The way an arm points on the picture: up at 0°, and round to the right. */
const wayOf = (degrees) => [Math.sin((degrees * Math.PI) / 180), -Math.cos((degrees * Math.PI) / 180)];
/** The arm at a point, as the name of its setting: the nearest one, from a little off the middle of its detector to its letter. */
function armAt(p, { params, w, h }) {
  const { beam, dial, ends } = plan({ w, h });
  const all = ends.flatMap((x, side) => ARMS[side].map((name) => {
    const [dx, dy] = wayOf(params[name]);
    const along = Math.min(Math.max((p.x - x) * dx + (p.y - beam) * dy, 0.3 * dial), dial + 18);
    return { name, side, off: Math.hypot(p.x - x - along * dx, p.y - beam - along * dy) };
  }));
  const best = all.reduce((one, it) => (it.off < one.off ? it : one));
  return best.off < (p.touch ? 24 : 14) ? best : null;
}
const release = (_, { keep }) => Boolean(delete keep.held);
const hand = {
  down(p, state) {
    const arm = armAt(p, state);
    if (!arm) return false;
    state.keep.held = arm;
    return true;
  },
  move(p, state, view) {
    const { held } = state.keep;
    if (!held) return false;
    const { ends, beam } = plan(state);
    const [x, y] = [p.x - ends[held.side], p.y - beam];
    if (Math.hypot(x, y) < 6) return true; // so near the middle it points nowhere
    // An arm goes from 0° to 180°, so on the other side it stays at the nearer end.
    const angle = x < 0 ? (y < 0 ? 0 : 180) : (Math.atan2(x, -y) * 180) / Math.PI;
    view.set({ [held.name]: 5 * Math.round(angle / 5) });
    return true;
  },
  up: release,
  cancel: release,
  over(p, state) {
    const name = p.touch ? null : armAt(p, state)?.name ?? null;
    if (name === (state.keep.over ?? null)) return false;
    state.keep.over = name;
    return true;
  },
  leave(_, { keep }) {
    if (!keep.over) return false;
    keep.over = null;
    return true;
  },
};

export default define({
  name: "bell",
  title: "Bell test",
  line: "Pairs of spins agree more than any answers fixed in advance could.",
  thumb: { from: 12, to: 9000, log: true, hold: 1 },
  params: {
    source: choice("What the pairs share", [["quantum", "Entanglement"], ["local", "A hidden direction"]], "quantum"),
    rate: choice("Pairs each second", [[2, "2"], [20, "20"], [200, "200"], [2000, "2,000"]], 20),
    a: dial("Left detector, a", BELL.best[0]),
    a2: dial("Left detector, $a'$", BELL.best[1]),
    b: dial("Right detector, $b$", BELL.best[2]),
    b2: dial("Right detector, $b'$", BELL.best[3]),
    quality: range("Quality of the entanglement", [0, 100, 1], 100, { text: (v, p) => (quantum(p) ? `${Math.round(v)}%` : ""), off: (p) => !quantum(p) }),
    wrong: range("Answers read wrongly", [0, 20, 0.5], 0, {
      advanced: true, exact: true, unit: "%", text: (v) => `${+v.toFixed(2)}%`, note: "How often each detector says + for − or − for +. Of $S$, $(1 - 2 \\times \\mathrm{this})^2$ is left.",
    }),
    missed: range("Spins that a detector misses", [0, 50, 0.1], 0, {
      advanced: true, exact: true, unit: "%", text: (v) => `${+v.toFixed(2)}%`, note: "No answer goes down as + on the left and − on the right, so no pair is left out and nobody has to trust that those seen are a fair sample. At the best angles $S$ passes 2 only while fewer than 17.2% are missed.",
    }),
  },
  presets: { "Best angles for $S$": Object.fromEntries(["a", "a2", "b", "b2"].map((k, i) => [k, BELL.best[i]])) },
  clock: { unit: "pairs", step: 1, pace: (p) => p.rate },
  still: 2000,
  simulate: (p, { random }) => {
    const run = new BellRun({ angles: [p.a, p.a2, p.b, p.b2], visibility: p.quality / 100, source: p.source, wrong: p.wrong / 100, missed: p.missed / 100 }, { random });
    // Only how fast they come may change without a new count.
    run.set = (now, changed) => changed.every((k) => k === "rate") && Boolean(setPace(run, now));
    return setPace(run, p);
  },
  readings: ({ n, S, sigmaS, limit }) => ({ n, S, sigmaS, limit }),

  pictures: { stage: canvas(draw, {
    hand,
    label: "A source sends pairs of spins to two detectors. Below, the value of S as pairs are counted, against the local bound of 2 and the quantum bound of 2√2. Each detector has two arms, one for each of its settings, and they can be dragged round.",
  }) },

  sound: {
    says: "Each pair that is drawn sounds when it arrives, the left detector on the left and the right one on the right. Plus is the high note and minus the low one, so two sides that agree are in unison. With headphones on, each side by itself is a string of notes at random.",
    hear: ({ frame, params, t }, was) => frame.latest.flatMap(({ n, outcome }) => {
      const at = n + FLIGHT * params.rate;
      if (at <= was.t || at > t) return [];
      return [outcome < 2, outcome % 2 === 0].map((plus, side) => ({ pitch: plus ? 660 : 440, seconds: 0.35, side: side ? 0.9 : -0.9, loud: 0.16, t: at }));
    }),
  },
  words: [STORY, "$S$ adds up how well the answers agree over the four pairs of settings. If the answers were fixed at the source, $S$ could not pass 2 except by luck. Quantum pairs reach $2\\sqrt{2}$, about 2.83.", "Drag an arm of a detector to turn it. The count then begins again."],
  tell: ({ n, counts, expected, limit, E, S, sigmaS }, p) => {
    const enough = n >= 20;
    const digits = sigmaS < 0.02 ? 3 : 2;
    const above = (S - BELL.local) / sigmaS;
    return {
      story: quantum(p)
        ? "Each pair leaves the source with its two spins opposite but neither one decided. Each side picks one of two directions at random and finds + or −."
        : "Here each pair leaves with a hidden direction that both carry, and each side answers from that and its own setting. However you turn the detectors, a model like this stays at 2 or below.",
      figure: [enough ? S.toFixed(digits) : "–", `± ${enough ? sigmaS.toFixed(digits) : "–"}, from ${count(n)} pairs`],
      rows: [
        ["This run is", !enough ? "too few pairs yet" : above > 1 ? `${above.toFixed(1)} standard errors above 2` : above > -1 ? "within one standard error of 2" : "below 2"],
        ["$S$ these settings tend to", limit.toFixed(3)],
        ...["a, $b$", "a, $b'$", "$a'$, $b$", "$a'$, $b'$"].map((pair, i) => [
          `Agreement at ${pair}`,
          counts[i].some(Boolean) ? `${signed(E[i], 2, "+")}, expected ${signed(expected[i], 2, "+")}` : "–",
        ]),
      ],
    };
  },
  leavesOut: "The outcomes are drawn from the quantum rules, so the lab can't test them. Where and when the detectors are set is left out too, and so it says nothing about a signal that might run from one to the other.",
  notes: [
    ["The pairs", "These are simulated spins in the singlet state, so the test shows what quantum mechanics predicts and proves nothing about nature. Every pair gets settings chosen at random and one outcome drawn from the quantum probabilities."],
    ["The numbers", "The band is one standard error. Agreement is the mean product of the two answers. Quality below 100% mixes in pairs with random answers. A detector that reads some answers wrongly takes $S$ down in the same way, whatever the pairs share."],
    ["Missed spins", "If a test leaves out the pairs that were not seen whole, a model with fixed answers can cheat by choosing which ones are seen. This is the detection loophole. Counting every pair closes it, but then the detectors must see more than $2/(1 + \\sqrt{2})$, or 82.8%, of the spins (Garg and Mermin, Physical Review D 35, 3831, 1987)."],
  ],
  slide: {
    words: {
      a: "$a$", a2: "$a'$", b: "$b$", b2: "$b'$", local: "local bound, 2", quantum: "quantum, $2\\sqrt2$",
      S1: "1", S2: "2", S3: "3", S4: "4", n1: "10", n2: "100", n3: "1000", n4: "10\\,000",
    },
    steps: [
      { time: 30, say: "After 30 pairs, $S$ is still mostly luck." },
      { time: 5000, seconds: 5, say: "After 5000 it has settled at $2\\sqrt2$, well above the bound." },
      { source: "local", say: "If a hidden direction fixes the answers at the source, it stays at 2 or below." },
    ],
    controls: { quality: { caption: "Quality of the entanglement, in \\%" } },
    notes: "Drag an arm of a detector to turn it. The count then begins again at the new angles.",
  },
});

function draw(c, { frame, params, t, theme, w, h, still, room, hands, slide, keep }) {
  const { n, history, S, sigmaS, latest } = frame;
  const { small, gutter, beam, dial, ends } = plan({ w, h });
  const middle = w / 2;
  c.textBaseline = "middle";

  // The line of flight, the source, and a detector at each end with its two settings.
  polyline(c, [[ends[0] + dial, beam], [ends[1] - dial, beam]], theme.line, 1);
  glow(c, middle, beam, 26, theme);
  const age = (pair) => (still ? Infinity : (t - pair.n) / params.rate);
  const arrived = latest.findLast((pair) => age(pair) >= FLIGHT);
  ends.forEach((x, side) => {
    disc(c, x, beam, dial, theme.well, theme.rule);
    const mine = arrived && (side === 0 ? arrived.setting >> 1 : arrived.setting & 1);
    [0, 1].forEach((k) => {
      const name = ARMS[side][k];
      const [dx, dy] = wayOf(params[name]);
      const on = mine === k;
      polyline(c, [[x, beam], [x + dx * dial * 0.8, beam + dy * dial * 0.8]], on ? theme.strong : theme.rule, on ? 3 : 1.5);
      if (hands) { // a knob to drag it by
        const held = name === (keep.held?.name ?? keep.over);
        disc(c, x + dx * dial * 0.8, beam + dy * dial * 0.8, held ? 6 : 4, theme.paper, held || on ? theme.strong : theme.soft, held ? 2.5 : 1.5);
      }
      c.font = `italic 16px ${SERIF}`;
      c.textAlign = "center";
      c.fillStyle = on ? theme.strong : theme.soft;
      word(c, name, ["a", "a′", "b", "b′"][2 * side + k], x + dx * (dial + 13), beam + dy * (dial + 13));
    });
    if (!arrived) return;
    const plus = side === 0 ? arrived.outcome < 2 : arrived.outcome % 2 === 0;
    const [bx, by] = [x + (side === 0 ? 1 : -1) * (dial + 30), beam + dial * 0.75];
    disc(c, bx, by, 13, plus ? theme.strong : theme.paper, theme.strong);
    c.font = `600 18px ${SANS}`;
    c.fillStyle = plus ? theme.paper : theme.strong;
    c.fillText(plus ? "+" : "−", bx, by + 1);
  });
  for (const pair of latest) {
    const s = age(pair) / FLIGHT;
    if (s >= 1) continue;
    ends.forEach((x, side) => {
      const to = x + (side === 0 ? dial : -dial);
      const px = middle + (to - middle) * s;
      const tail = middle + (to - middle) * Math.max(s - 0.14, 0);
      const g = c.createLinearGradient(tail, 0, px, 0);
      g.addColorStop(0, theme.veil(0));
      g.addColorStop(1, theme.veil(0.9));
      polyline(c, [[tail, beam], [px, beam]], g, 2.5);
      disc(c, px, beam, 4.5, theme.strong);
    });
  }

  // S against the number of pairs, from 10 on a logarithmic scale.
  const top = beam + dial + 40;
  const bottom = h - 34 - room;
  const left = gutter + 34;
  const right = w - gutter - (small ? 4 : 120);
  const [low, high] = [0.8, 4.05];
  const decades = Math.max(3, Math.ceil(Math.log10(Math.max(n, 10)) * 1.0001));
  const x = (n) => left + ((Math.log10(n) - 1) / (decades - 1)) * (right - left);
  const y = (S) => bottom - ((Math.min(Math.max(S, low), high) - low) / (high - low)) * (bottom - top);
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  for (let d = 1; d <= decades; d++) {
    polyline(c, [[x(10 ** d), bottom], [x(10 ** d), bottom + 5]], theme.rule, 1);
    c.textAlign = d === decades ? "right" : "center";
    const last = d === decades ? 6 : 0;
    word(c, `n${d}`, count(10 ** d), x(10 ** d) + last, bottom + 16, last ? { middle: x(10 ** d) + last - c.measureText(count(10 ** d)).width / 2 } : {});
  }
  c.textAlign = "right";
  for (const S of [1, 2, 3, 4]) word(c, `S${S}`, String(S), left - 8, y(S));
  polyline(c, [[left, bottom], [right, bottom]], theme.rule, 1);
  c.fillStyle = theme.veil(0.05);
  c.fillRect(left, y(BELL.local), right - left, bottom - y(BELL.local));
  polyline(c, [[left, y(BELL.local)], [right, y(BELL.local)]], theme.strong, 1.5);
  polyline(c, [[left, y(BELL.quantum)], [right, y(BELL.quantum)]], theme.soft, 1.5, [6, 6]);
  c.textAlign = small ? "right" : "left";
  const tag = small ? right : right + 10;
  c.fillStyle = theme.ink;
  word(c, "local", "local bound, 2", tag, y(BELL.local) + (small ? 5.5 + 0.5 * sizeOf("local", 13) : 0));
  c.fillStyle = theme.soft;
  word(c, "quantum", "quantum, 2√2", tag, y(BELL.quantum) - (small ? 3.5 + (slide ? 0.75 : 0.5) * sizeOf("quantum", 13) : 0));
  const line = n > 10 ? [...history, [n, S, sigmaS]] : history;
  if (line.length < 2) return;
  c.beginPath();
  line.forEach(([n, S, e], i) => c[i ? "lineTo" : "moveTo"](x(n), y(S + e)));
  for (const [n, S, e] of line.toReversed()) c.lineTo(x(n), y(S - e));
  c.fillStyle = theme.veil(0.2);
  c.fill();
  polyline(c, line.map(([n, S]) => [x(n), y(S)]), theme.strong, 2.5);
  disc(c, x(n), y(line.at(-1)[1]), 5, theme.strong);
}
