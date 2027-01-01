// A qubit's state is sent from Alice to Bob with half a pair each and two bits, run after run. What Bob holds at every moment is worked out
// from the state of all three qubits; only Alice's answers and the check at the end are chance. That is `send: "qubit"`, and it is in this file. A cat
// written in many qubits is in parts/teleport-cat.js, and half of a pair, with entanglement swapped, in parts/swapping.js.

import { qm } from "./kit/qm.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, glow, percent, polyline } from "./kit/draw.js";
import { Globe } from "./kit/globe.js";
import { canvas } from "./kit/pictures.js";
import { startHand, startRing } from "./parts/start-ring.js";
import * as Swap from "./parts/swapping.js";
import * as Cat from "./parts/teleport-cat.js";
import { bound, bounce, ease, flash, step } from "./parts/teleport-steps.js";

export const SHOWN = 6; // seconds that a drawn run takes
/** The steps of a drawn run, as shares of it. */
export const STEPS = { ask: 0.2, send: 0.34, turn: 0.64, there: 0.8 };
const AXES = [null, [0, 0, 1], [1, 0, 0], [0, 1, 0]]; // what Bob turns about after each answer
const BITS = ["00", "01", "10", "11"];
const GATES = ["–", "Z", "X", "Y"]; // the half turn that Bob gives his qubit after each answer
const CLASSICAL = 2 / 3;

export const arrowOf = ({ tilt, turn }) => {
  const [a, b] = [(tilt * Math.PI) / 180, (turn * Math.PI) / 180];
  return [Math.sin(a) * Math.cos(b), Math.sin(a) * Math.sin(b), Math.cos(a)];
};
/** `v` turned by `angle` about the unit vector `k`. */
const turned = (v, k, angle) => {
  const [c, s] = [Math.cos(angle), Math.sin(angle)];
  const along = (1 - c) * (k[0] * v[0] + k[1] * v[1] + k[2] * v[2]);
  return [v[0] * c + (k[1] * v[2] - k[2] * v[1]) * s + k[0] * along, v[1] * c + (k[2] * v[0] - k[0] * v[2]) * s + k[1] * along, v[2] * c + (k[0] * v[1] - k[1] * v[0]) * s + k[2] * along];
};

/** How well a state arrives. Half turns that are out by `slip` matter in three runs of four, and come to the same for every state. */
export const arrives = (quality, slip = 0) => (slip ? (1 + (quality * (1 + Math.cos(slip))) / 2) / 2 : qm.teleport.fidelity(quality));

export class Teleporting {
  t = 0;
  n = 0; // runs drawn, one ahead of those that are over
  passed = 0;
  answers = [0, 0, 0, 0];
  results = {}; // quality and what Bob does → runs, and how many arrived
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.#take(params);
    this.#run();
  }
  #take(params) {
    this.params = params;
    this.v = arrowOf(params);
    this.arrows = qm.teleport.arrows(this.v, { quality: params.quality / 100 });
    this.slip = (params.slip * Math.PI) / 180;
    this.every = Math.max(1, Math.round(params.rate * SHOWN));
  }
  /** Another state, pair or pace: the count starts afresh, and the chart keeps what other pairs gave. */
  set(params, changed) {
    if (changed.includes("send")) return false;
    const count = changed.some((k) => k !== "rate");
    this.#take(params);
    if (count) {
      this.passed = 0;
      this.answers = [0, 0, 0, 0];
      this.from = this.n - 1;
      const { answer } = this.now;
      this.now = this.#check(answer);
    }
    return true;
  }
  /** Bob's qubit is measured along the arrow that was sent. Does it come out as that state would? */
  #check(answer) {
    const { arrows, params, v, slip } = this;
    const held = params.bits !== "use" ? arrows[answer]
      : slip && AXES[answer] ? turned(arrows[answer], AXES[answer], Math.PI + slip) : qm.teleport.fix(arrows[answer], answer);
    const chance = (1 + held[0] * v[0] + held[1] * v[1] + held[2] * v[2]) / 2;
    return { answer, passed: this.random() < chance };
  }
  #run() {
    this.now = this.#check(Math.floor(this.random() * 4));
    this.n++;
    if (this.shown === undefined || (this.n - 1) % this.every === 0) this.shown = this.now.answer;
  }
  advance(by) {
    this.t += by;
    while (this.n <= Math.floor(this.t + 1e-9)) {
      const { answer, passed } = this.now;
      this.answers[answer]++;
      this.passed += passed;
      const { quality, bits, slip } = this.params;
      const it = (this.results[`${quality} ${bits} ${slip}`] ??= { quality: quality / 100, bits, slip, runs: 0, passed: 0 });
      it.runs++;
      it.passed += passed;
      this.#run();
    }
  }
  frame() {
    const { t, n, from = 0, every, shown, v, arrows, answers, passed, params, results } = this;
    const runs = n - 1 - from;
    const s = (t / every) % 1;
    const told = params.bits === "use";
    const axis = AXES[shown];
    const spun = s <= STEPS.turn ? 0 : Math.min(1, (s - STEPS.turn) / (STEPS.there - STEPS.turn));
    const quality = params.quality / 100;
    const mean = (passed + 1) / (runs + 2);
    return {
      s, answer: s >= STEPS.ask ? shown : null, v, arrows, runs, answers: answers.slice(), share: runs > 0 ? passed / runs : null, error: Math.sqrt((mean * (1 - mean)) / (runs + 3)),
      held: told && s >= STEPS.turn ? (axis ? turned(arrows[shown], axis, (Math.PI + this.slip) * spun * spun * (3 - 2 * spun)) : arrows[shown]) : null,
      expected: told ? arrives(quality, this.slip) : 0.5, quality,
      results: Object.values(results).filter((r) => r.bits === params.bits && (params.bits === "ignore" || r.slip === params.slip) && r.runs >= 20).map(({ quality, runs, passed }) => {
        const p = (passed + 1) / (runs + 2);
        return { quality, value: passed / runs, error: Math.sqrt((p * (1 - p)) / (runs + 3)) };
      }),
    };
  }
}

/** One run, step by step. What Bob ends up with is only as good as the pair: his arrow has the direction of Alice's and `quality` of its length. */
function slowly(s, answer, quality, slip) {
  const whole = quality > 0.995;
  if (s < STEPS.ask) {
    // White noise leaves a pair entangled only while more than a third of its correlation is left.
    const pair = whole ? "an entangled pair" : quality > 1 / 3 ? "a worn pair, which is still entangled" : quality ? "a pair too worn to be entangled" : "a pair that is nothing but noise";
    return `Alice has a qubit in a state that she does not know. She and Bob each hold half of ${pair}, and neither half has an arrow of its own.`;
  }
  if (s < STEPS.send) {
    return `Alice measures her qubit together with her half of the pair. Her arrow is gone: a quantum state can be moved, but never copied. ${
      whole ? "Bob's qubit is now one of four arrows." : quality ? "Bob's qubit is now one of four arrows, all of them shorter than hers was." : "Nothing of it has reached Bob's qubit, which still has no arrow."}`;
  }
  if (s < STEPS.turn) {
    return `Her answer is one of four, so two bits hold it: ${BITS[answer]}. They travel to Bob like any message, no faster than light. ${
      quality ? "Until then he cannot tell his four arrows apart." : "This time there is nothing for them to put right."}`;
  }
  const does = answer === 0 ? "so Bob does nothing" : `so Bob gives his qubit half a turn about ${"zxy"[answer - 1]}`;
  if (slip && answer && quality) return `The bits say ${BITS[answer]}, ${does}. But it is out by ${Math.abs(slip)}°, so ${whole ? "" : "besides being shorter "}his arrow ends up beside the one that Alice had.`;
  const has = whole ? (answer === 0 ? "His arrow is already the one that Alice had." : "Now it is the state that Alice had.")
    : quality ? `His arrow ${answer === 0 ? "already points" : "now points"} as Alice's did, but it has only ${Math.round(100 * quality)}% of the length. The noise of the pair stays in it.`
      : "It makes no difference. His qubit has no arrow, and the check is a coin toss.";
  return `The bits say ${BITS[answer]}, ${does}. ${has}`;
}

/** The words of one qubit on its way. */
function tellQubit({ s, answer, runs, share, error, expected, answers, quality }, p) {
  const slow = p.rate < 1;
  return {
    story: p.bits === "ignore"
      ? `${quality ? "Without the two bits Bob has one of four arrows and no way to know which. Over many runs they cancel out." : "Nothing is left of the link between the pair, and the two bits never arrive."} Whatever he measures, he gets a coin toss, and Alice's state has not reached him.`
      : !slow
        ? quality < 1 / 3 + 0.005
          ? "This pair is so worn that Alice might as well measure her qubit and phone Bob the result. A pair has to be better than this to be of any use."
          : quality < 0.995
            ? "A worn pair makes Bob's arrow shorter than Alice's was. Some runs then fail the check, and more often the worse the pair is."
            : p.slip ? "The pair is perfect, but Bob's half turns are not, so his arrow often ends up beside the one that Alice had. Some runs then fail the check."
            : "With a perfect pair the state arrives every time. Each run is checked by measuring Bob's qubit along the arrow that Alice sent."
        : slowly(s, answer, quality, p.slip),
    figure: [share === null ? "–" : percent(share), share === null ? "of runs pass the check, once the first ends" : `of runs pass the check, ± ${(100 * error).toFixed(1)}%`],
    key: "Line: expected. Dots: runs so far, for each pair that was tried. Dashed: two thirds, the best on average with no pair at all.",
    rows: [
      ["Expected", percent(expected)],
      ["Alice's answers 00, 01, 10, 11", runs ? answers.map((a) => `${Math.round((100 * a) / runs)}%`).join(", ") : "–"],
      ["Length of Bob's arrow before the bits", "0"],
      ["and after", p.bits === "use" ? quality.toFixed(2) : "0"],
      ["Runs", count(runs)],
    ],
  };
}

const one = ({ send }) => send === "qubit";
/** The ring round Alice's arrow, in the steps of its two sliders. */
const five = (v) => 5 * Math.round(v / 5);
const ring = startHand(({ polar, azimuth }) => ({ tilt: five(polar), ...(azimuth === undefined ? {} : { turn: five(azimuth) % 360 }) }));
const swapping = {
  Run: Swap.Swapping, draw: Swap.drawSwap, chart: Swap.chartSwap, tell: Swap.tellSwap, lasts: () => Swap.LASTS, still: 60.7,
  readings: ({ all, strength, error, expected, quality }) => ({ runs: all, strength, error, expected, quality }),
};
/** What each thing that can be sent has of its own. */
const KINDS = {
  qubit: { Run: Teleporting, draw, chart, tell: tellQubit, lasts: () => SHOWN, still: 60.72, readings: ({ runs, share, error, expected, quality }) => ({ runs, share, error, expected, quality }) },
  half: swapping,
  swap: swapping,
  cat: {
    Run: Cat.Shipping, draw: Cat.drawCat, chart: Cat.chartCat, tell: Cat.tellCat, lasts: Cat.lastsOf, still: 60.7,
    readings: ({ runs, qubits, gone, right, intact, quality, loss }) => ({ runs, qubits, measured: gone, right, intact, quality, loss }),
  },
};

export default define({
  name: "teleportation",
  title: "Teleportation",
  thumb: { from: 0, to: 0.99, params: { send: "cat" }, seconds: 9, hold: 1.2, width: 640 },
  line: "Send a qubit, half of an entangled pair or a whole cat, with shared pairs and a few bits.",
  params: {
    send: choice("What is sent", [["qubit", "Qubit"], ["half", "Half a pair"], ["swap", "Swap"], ["cat", "Cat"]], "qubit"),
    tilt: range("Tilt of Alice's arrow", [0, 180, 5], 60, { text: (v) => `${Math.round(v)}°`, when: one }),
    turn: range("Its phase", [0, 355, 5], 130, { text: (v) => `${Math.round(v)}°`, when: one }),
    quality: range(({ send }) => ({ swap: "Quality of both pairs", cat: "Quality of each pair" })[send] ?? "Quality of the shared pair", [0, 100, 1], 100, { text: (v) => `${Math.round(v)}%` }),
    loss: range("Pairs lost on the way", [0, 90, 1], 0, { text: (v) => `${Math.round(v)}%`, when: ({ send }) => send === "cat" }),
    lost: choice("When a pair is lost", [["go", "Go on without it"], ["again", "Send another first"]], "go", { when: ({ send, loss }) => send === "cat" && loss > 0 }),
    bits: choice("When the bits arrive", [["use", "Bob does what they say"], ["ignore", "Bob never hears them"]], "use", { when: ({ send }) => send !== "swap" }),
    order: choice("The middle measures", [["first", "Before Alice and Bob"], ["last", "After them"]], "first", { when: ({ send }) => send === "swap" }),
    middle: choice("It measures its two qubits", [["together", "Together"], ["apart", "One by one"]], "together", { when: ({ send }) => send === "swap" }),
    way: choice("The qubits go", [["batch", "In one batch"], ["single", "One by one"]], "batch", { when: ({ send, rate }) => send === "cat" && rate <= 1 }),
    rate: choice("Runs each second", [[1 / SHOWN, "One at a time"], [50, "50"], [2000, "2,000"]], 1 / SHOWN),
    pixels: choice("Pixels of the cat", [[16, "16 × 16"], [32, "32 × 32"], [64, "64 × 64"], [128, "128 × 128"]], 64, {
      advanced: true, whole: true, when: ({ send }) => send === "cat", note: "Twice as many each way take two more qubits, two more pairs and four more bits. The largest has 16,384 pixels in 14 qubits.",
    }),
    slip: range("Bob's half turns are out by", [-90, 90, 1], 0, {
      when: one, advanced: true, exact: true, unit: "°", text: (v) => `${+v.toFixed(1)}°`.replace("-", "−"), off: ({ bits }) => bits === "ignore", note: "He turns his qubit by half a turn and this much more, for three of Alice's four answers.",
    }),
  },
  presets: {
    "A worn-out pair": { send: "qubit", quality: 33, rate: 2000 },
    "Cut the line": { send: "qubit", bits: "ignore", rate: 2000 },
    "The cat, dot by dot": { send: "cat", quality: 100, loss: 0, bits: "use", rate: 2000 },
    "A cat with ghosts": { send: "cat", quality: 90, loss: 0, bits: "use", rate: 2000 },
    "Lost on the way": { send: "cat", quality: 100, loss: 20, lost: "go", bits: "use", rate: 1 / SHOWN },
    "Entangled after the fact": { send: "swap", quality: 100, order: "last", middle: "together", rate: 1 / SHOWN },
  },
  modes: "send",
  // A run that is drawn step by step takes longer where there is more to see.
  clock: { unit: "runs", step: 0.05, pace: (p) => (p.rate > 1 ? p.rate : 1 / KINDS[p.send].lasts(p)), most: 4000 },
  still: (p) => (p.rate > 1 ? 40000 : KINDS[p.send].still),
  simulate: (p, more) => new KINDS[p.send].Run(p, more),
  readings: (frame, p) => KINDS[p.send].readings(frame),

  pictures: {
    stage: canvas((c, state) => KINDS[state.params.send].draw(c, state), {
      home: () => ({ yaw: 2.6, pitch: 0.3 }),
      low: -1.2,
      high: 1.2,
      hand: { ...ring, down: (p, state, view) => one(state.params) && ring.down(p, state, view), over: (p, state, view) => one(state.params) && ring.over(p, state, view) },
      label: "Qubit: two balls, on the left Alice's qubit as an arrow, on the right Bob's. A shared pair links them, and two bits travel along a wire. At the end Bob's arrow points as Alice's did. The ring round Alice's arrow can be dragged, and arrow keys turn both balls. Cat: the same with two pictures, of which the left one fades as it is measured and the right one is scrambled until the bits arrive. Between them is the circuit, a row for each qubit, and under them a log of the bits that were measured. Dots run along the rows, a gate grows when it acts, and a measurement flashes. Half a pair, and swap: four qubits in a row whose links change, and bars for how alike the results at the two ends are.",
    }),
    chart: canvas((c, state) => KINDS[state.params.send].chart(c, state), { label: "How well the state arrives, or how much entanglement does, against the quality of the pairs, with the best that works without any" }),
  },

  words: [
    STORY,
    "Four things to keep straight. Nothing is copied: measuring destroys the original. Nothing outruns light: until the ordinary bits arrive, all is noise at the other end. Nobody learns the state: every answer is equally likely, whatever is sent. And no matter travels, only the state it is in, onto matter that is already there.",
    "With one qubit, drag the ring round Alice's arrow to send another state.",
  ],
  tell: (frame, p) => KINDS[p.send].tell(frame, p),
  leavesOut: "Time. In a real network qubits fade while they wait for the bits, and the more so the further these have to travel. Gates and measurements are perfect, apart from Bob's half turns if you set them out.",
  notes: [
    ["The steps, for one qubit", "The pair starts as $(|00\\rangle + |11\\rangle)/\\sqrt{2}$. Alice's measurement asks which of the four entangled states of this kind her two qubits are in. Each answer leaves Bob's qubit turned by nothing, or by half a turn about $z$, $x$ or $y$. Bennett and others proposed it in 1993 (Physical Review Letters 70, 1895)."],
    ["The pair", "Its quality is the share of its correlation that is left after white noise. Bob's arrow then has that share of its length, and the state arrives with a fidelity of (1 + quality)/2. Measuring the qubit and telling Bob the result reaches $2/3$ on average over all states, so a pair helps only above a quality of $1/3$."],
    ["The check", "Each run ends with Bob's qubit measured along the arrow that was sent, and each outcome is drawn from the quantum probability. Alice's answers are drawn with equal chance, as the state of the three qubits has it. The gates and the measurement are perfect, unless you put Bob's half turns out in the advanced settings: by an angle δ, his arrow keeps on average $(1 + \\cos \\delta)/2$ of what it had along Alice's."],
    ["The cat as a state", "It has 64 × 64 = 4,096 pixels, and 12 qubits have $2^{12} = 4,096$ amplitudes: six qubits count the rows in binary, and six the columns. The size of each amplitude squared is the brightness of its pixel, and its phase is the colour. So the picture is not a cat, but it is one quantum state. The 12 qubits go one by one, each with a pair and two bits of its own, and that sends the whole, with everything between them. While some have gone and some have not, neither side has the picture. Each square then shows the chances of the qubits on that side. In colour is one part of them, the one in which the qubits that have gone would all be found in $|0\\rangle + |1\\rangle$, and the rest is grey. That is only a way to draw it: grey does not measure entanglement, and a state with none can look grey too."],
    ["What a scramble does", "Each answer leaves Bob's qubit as it was, or flips it, or changes the sign of its $|1\\rangle$, or both. A flip swaps neighbouring stripes of the picture, half of it wide for the first qubit and one pixel for the last. A sign turns every other stripe over to the opposite colour. Before the bits arrive the picture runs through a few of the $4^{12}$ ways, at random, because nobody on Bob's side can say which it is. The mean over all of them is an even grey."],
    ["What Bob can see", "Never the picture itself. Whoever looks at the 12 qubits finds one pixel, and the state is gone. The still picture is worked out here from all amplitudes, which only a computer that follows the qubits has. With 50 runs a second or more, Alice sends a new cat each time and Bob's looks are drawn as dots."],
    ["Worn pairs", "Each pair does what a perfect one would with the chance (1 + 3 × quality)/4, and all 12 do with that to the power 12. At a quality of 99% that is 91%, and at 90% it is 39%. A look then finds each digit of a pixel's address flipped with the chance (1 − quality)/2."],
    ["One by one, or in one batch", "In a batch, Alice measures all qubits, then all bits travel, and then Bob puts all of them right. One by one, each qubit goes through all three before the next one starts. The cat that arrives is the same, and so are the chances of all results, because what is done to one qubit does not disturb the others. What differs is the cost. One by one, Bob waits for bits 12 times and not once, but the two need to keep only one pair at a time. Halfway, some of the qubits are at each end and still belong to one state."],
    ["Lost pairs", "Light in a good fibre loses 0.2 dB each kilometre, so 5% of the photons are gone after 1 km, half after 15 km and 90% after 50 km. If Bob's half of a pair is lost and Alice measures all the same, that qubit of the cat is destroyed and Bob has nothing for it. He takes a coin instead: a qubit that is 0 or 1 with even odds. The cat is then mixed with itself, moved by what that digit is worth. If nobody notes which pairs were lost, this is exactly a pair of the quality (1 − loss) × quality. If they note it, there is something better to do: wait until all pairs have arrived, and measure the cat only then. That takes $12/(1 - \\mathrm{loss})$ pairs on average, and the cat takes no harm. The cat itself never travels the lossy road, only halves of pairs do, and those can be sent again."],
    ["The circuit and the log", "Each row is one qubit of the cat, named by the digit that it stands for: 'row 4' is worth 4 in the number of the row. From the left come the cat's qubit and the two halves of a pair. A CNOT from the cat's qubit onto Alice's half, a Hadamard gate $H$ on the cat's qubit and a reading of both are what measuring the two together means. A full dot is a qubit with the state that is sent, and an open one half of a pair, which has no state of its own. A gate grows for a moment when it acts, and a measurement flashes. No dot goes from Alice to Bob, because only the bits do. Of the two bits, the first says whether Bob has to flip his qubit, $X$, and the second whether to change the sign of its $|1\\rangle$, Z. For 11 he does both, which is half a turn about $y$. Where rows are low, one box stands for all of Alice's gates. A cross is a lost pair, and ×3 after a name says that it took three pairs until one arrived. The log keeps the two bits of every qubit and the pixel that a look at Bob's qubits found at the end. Read down a column: 00, 01, 10 and 11 come equally often, whatever the picture is."],
    ["Half a pair, and swapping", "They are the same act. Alice's measurement joins her half of one pair to her half of another, and that leaves the two far ends in one of four entangled states. Told from Bob's end, half of a pair was teleported to him. Told from the middle, the entanglement of two pairs was swapped. Żukowski and others proposed it in 1993, and Pan and others did it with photons in 1998 (Physical Review Letters 80, 3891)."],
    ["The heaps", "In each run both ends measure along $x$, $y$ or $z$, the same for both. A bar shows how often they came out alike less how often opposite. For any two qubits that are not entangled, the sizes of the three bars add up to 1 at most, and here they can reach 3. In one heap the four kinds of runs cancel out, so there is nothing to see until the middle's answers come."],
    ["If the middle measures last", "The numbers do not change, since the quantum probabilities do not ask who measured first. It has been done, with four photons: Ma and others, Nature Physics 8, 480 (2012). Nothing in the past is altered. The lists at the ends stay as they are, and the late answer only sorts them. If the middle looks at its qubits one by one instead, there is a way to sort too, but none that shows entanglement."],
    ["How far experiments are", "Among the largest: the state of two photons at once (Zhang and others, Nature Physics 2, 678 (2006)), one logical qubit spread over seven ions (Ryan-Anderson and others, arXiv:2404.16728), and the common swing of the spins of $10^{11}$ to $10^{12}$ caesium atoms, half a metre away (Krauter and others, arXiv:1212.6746). The furthest here is a photon's polarisation, up to 1,400 km to a satellite (Ren and others, arXiv:1707.00934). A real cat has some $10^{26}$ atoms, each with a place and a motion entangled with the rest and with the air. Nobody knows how to do that, and Bob would need as many atoms at his end."],
  ],
});

function draw(c, state) {
  const { frame, params, angle, theme, w, h, keep, room, head = 0 } = state;
  const { s, answer, v, arrows, held } = frame;
  const fast = params.rate > 1;
  const small = w < 620;
  const stacked = w < 0.95 * h;
  const bottom = h - room;
  const above = head && head + 21; // under the buttons along the top, and the steps, which only stand there with them
  const tall = bottom - above;
  const radius = stacked ? Math.min(w * 0.27, tall * 0.16) : Math.min(w * 0.17, tall * 0.34, 210);
  const [ax, ay] = stacked ? [w * 0.5, above + tall * 0.07 + 24 + radius] : [Math.max(w * 0.2, radius * 1.25), above + tall * 0.52];
  const [bx, by] = stacked ? [w * 0.5, bottom - 24 - radius * 1.12] : [w - ax, ay];
  const size = small ? 15 : 17;
  c.textBaseline = "middle";
  if (head && !fast) {
    const cut = params.bits === "ignore";
    step(c, { w, y: head + 20, theme, now: s < STEPS.ask ? 0 : s < STEPS.send ? 1 : s < STEPS.turn || cut ? 2 : 3, list: [["1", "A state to send"], ["2", "Alice measures it"], ["3", cut ? "The bits are lost" : "The bits travel"], ["4", "Bob puts it right"]] });
  }
  for (const [name, x, y, part] of [["Alice", ax, ay, "alice"], ["Bob", bx, by, "bob"]]) {
    const ball = new Globe(angle, [x, y], radius);
    ball.skin(c, { theme, keep: (keep[part] ??= {}) });
    ball.circles(c, theme);
    ball.letters(c, theme, [["|0⟩", [0, 0, 1], 1.14], ["|1⟩", [0, 0, -1], 1.14]], size);
    c.font = `${small ? 13 : 15}px ${SANS}`;
    c.fillStyle = theme.soft;
    c.textAlign = "left";
    if (stacked) c.fillText(name, 14, y);
    else {
      c.textAlign = "center";
      c.fillText(name, x, y - radius * 1.14 - 26);
    }
    if (part === "alice") {
      if (answer === null) ball.arrow(c, theme, v, { tip: small ? 7 : 9 });
      else { // where it was
        const fade = Math.max(0, 1 - (s - STEPS.ask) / 0.06);
        if (fade > 0) ball.arrow(c, theme, v, { strength: fade, tip: small ? 7 : 9 });
        disc(c, x, y, 4, theme.soft);
      }
      if (state.hands) keep.starts = [startRing(c, ball, v, state, small ? 8 : 10)];
    } else if (held) ball.arrow(c, theme, held, { tip: small ? 7 : 9 });
    else if (answer !== null) {
      const come = Math.min(1, (s - STEPS.ask) / 0.05);
      for (const a of arrows) ball.arrow(c, theme, a, { strength: 0.5 * come, tip: small ? 5 : 6, width: 2 });
      disc(c, x, y, 4, theme.strong);
    } else disc(c, x, y, small ? 5 : 6, theme.strong);
  }

  // The pair that they share, while it lasts, and the wire for the bits.
  const gap = radius * 1.32;
  const ends = stacked ? [[ax, ay + gap], [bx, by - gap]] : [[ax + gap, ay], [bx - gap, by]];
  const at = (u, off) => [ends[0][0] + u * (ends[1][0] - ends[0][0]) + (stacked ? off : 0), ends[0][1] + u * (ends[1][1] - ends[0][1]) + (stacked ? 0 : off)];
  const pair = (stacked ? -0.16 * w : -0.16 * bottom);
  const wire = -pair * 0.8;
  c.font = `13px ${SANS}`;
  const linked = Math.max(0, 1 - Math.max(0, s - STEPS.ask) / 0.05) * (0.25 + 0.75 * frame.quality);
  const wavy = bound(frame.quality);
  const wave = Array.from({ length: 81 }, (_, i) => at(i / 80, pair + (wavy ? (small ? 5 : 8) : 0) * Math.sin((i / 80) * 10 * Math.PI) * Math.sin((Math.PI * i) / 80)));
  const share = fast ? 1 : ease(s * SHOWN, 0.9); // the pair is made halfway, and its halves go to the two ends
  const [first, last] = [40 - Math.round(40 * share), 40 + Math.round(40 * share)];
  if (linked > 0 && frame.quality) {
    polyline(c, wave.slice(first, last + 1), theme.veil(0.85 * linked), wavy ? 2 : 1.5, wavy ? [] : [3, 6]);
    for (const u of [0.5 - share / 2, 0.5 + share / 2]) {
      glow(c, ...at(u, pair), small ? 10 : 16, theme);
      if (!fast && answer === null) disc(c, ...at(u, pair), small ? 3 : 4, theme.paper, theme.strong, 1.5);
    }
  }
  if (answer !== null && !fast) flash(c, ax, ay, radius * 0.9, theme, (s - STEPS.ask) * SHOWN);
  const word = (text, off, side) => {
    c.fillStyle = theme.soft;
    c.textAlign = stacked ? (side < 0 ? "right" : "left") : "center";
    c.fillText(text, ...(stacked ? [ends[0][0] + off + side * 24, (ends[0][1] + ends[1][1]) / 2] : [w / 2, ay + off + side * 24]));
  };
  if (linked > 0.05) word(small ? "pair" : "one shared pair", pair, -1);
  const cut = params.bits === "ignore";
  polyline(c, [at(0, wire), at(cut ? 0.55 : 1, wire)], theme.rule, 1.5);
  if (cut) polyline(c, [at(0.7, wire), at(1, wire)], theme.rule, 1.5);
  word(cut ? "wire cut" : small ? "two bits" : "two ordinary bits", wire, 1);
  if (answer !== null && !fast) {
    const u = Math.min(Math.max((s - STEPS.send) / (STEPS.turn - STEPS.send), 0), cut ? 0.5 : 1);
    const [x, y] = at(u, wire);
    const turn = !cut && s >= STEPS.turn; // the bits have become the gate that they ask for
    const half = (small ? 13 : 17) * (turn && answer ? bounce((s - STEPS.turn) * SHOWN) : 1);
    c.fillStyle = theme.paper;
    c.fillRect(x - half, y - half * 0.75, 2 * half, 1.5 * half);
    c.strokeStyle = theme.strong;
    c.lineWidth = 1.5;
    c.strokeRect(x - half, y - half * 0.75, 2 * half, 1.5 * half);
    c.fillStyle = theme.ink;
    c.textAlign = "center";
    c.fillText((turn ? GATES : BITS)[answer], x, y + 0.5);
  }
}

function chart(c, { frame: { results, quality }, params, w, h, theme }) {
  const [x, y] = [(q) => 6 + q * (w - 12), (f) => h - 6 - ((f - 0.4) / 0.62) * (h - 12)];
  polyline(c, [[0, y(0.4) + 5], [w, y(0.4) + 5]], theme.rule, 1);
  polyline(c, [[0, y(CLASSICAL)], [w, y(CLASSICAL)]], theme.soft, 1.5, [5, 5]);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.fillText("no pair needed", 4, y(CLASSICAL) - 6);
  c.textAlign = "right";
  c.fillText("a perfect pair", w - 4, h - 10);
  const line = (q) => (params.bits === "use" ? arrives(q, (params.slip * Math.PI) / 180) : 0.5);
  polyline(c, [[x(0), y(line(0))], [x(1), y(line(1))]], theme.strong, 1.5);
  polyline(c, [[x(quality), 0], [x(quality), h]], theme.line, 1);
  for (const r of results) {
    polyline(c, [[x(r.quality), y(Math.min(r.value + r.error, 1.02))], [x(r.quality), y(Math.max(r.value - r.error, 0.4))]], theme.strong, 1.5);
    disc(c, x(r.quality), y(Math.max(r.value, 0.4)), 4, theme.strong);
  }
}
