// The path integral of a free particle: every path adds an arrow whose direction is its action over ħ. Zigzags drawn at random, with a few kinks, many or
// as good as infinitely many; every path with one kink, in order; or all of them, slice by slice. And the same in imaginary time, where a path has a weight.

import { css, phaseColour } from "./kit/colour.js";
import { power } from "./kit/axes.js";
import { STORY, choice, define, range } from "./kit/define.js";
import { SANS, count, disc, percent, pixels, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { CUT, KinkSum, LINES, MAP, REACH, RandomPaths, Slices } from "./parts/path-sums.js";

const random = (p) => p.sum === "many" || p.sum === "infinite";
const sliced = (p) => p.sum === "slices";
const weighed = (p) => random(p) && p.imaginary === "yes";
const two = (v) => (Math.abs(v) < 0.005 ? 0 : v).toFixed(2).replace("-", "−");

const params = {
  sum: choice("Paths", [["many", "Many kinks"], ["infinite", "Infinite kinks"], ["one", "One kink"], ["slices", "Exact slices"]], "many"),
  wall: choice("In the way", [["none", "Nothing"], ["one", "One slit"], ["two", "Two slits"]], "none"),
  imaginary: choice("Time", [["no", "Real"], ["yes", "Imaginary"]], "no", { when: random }),
  kinks: range("Kinks in each path", [1, 24, 1], 9, { whole: true, when: (p) => p.sum === "many" }),
  slices: range("Slices of time, up to", [1, 64, 1], 16, { whole: true, when: sliced }),
  trap: range("Pull of the trap", [0, 1.2, 0.05], 1, { text: (v) => (v ? two(v) : "none"), when: sliced }),
  hbar: range("Size of ħ", [0.05, 1, 0.01], 0.3, { text: two }),
  detector: range("Detector", [-3, 3, 0.05], 0.8, { text: two }),
  separation: range("Slit separation", [0.8, 3, 0.05], 1.6, { text: two, when: (p) => p.wall === "two" }),
  width: range("Slit width", [0.1, 0.8, 0.05], 0.3, { text: two, when: (p) => p.wall !== "none" }),
  rate: choice("Paths each second", [[10, "10"], [200, "200"], [3000, "3,000"]], 200, { when: (p) => p.sum === "many" }),
  lines: range("Paths drawn as lines, at most", [10, 400, 10], LINES, { advanced: true, whole: true, when: (p) => p.sum === "many" || p.sum === "one", note: "Every path counts in the sum, drawn or not." }),
  spread: range("Extra action of the random paths", [0.1, 3, 0.1], 1, { advanced: true, when: (p) => random(p) && !weighed(p), text: (v) => `$${v.toFixed(1)}\\,\\hbar$ for each two kinks`, note: "The wilder the paths, the more of their arrows cancel." }),
  force: range("Steady force", [-3, 3, 0.1], 0, { advanced: true, when: (p) => !sliced(p) && !weighed(p), text: (v) => (v ? two(v) : "none"), note: "The path of least action is then a parabola, the way a ball flies, and the arrows line up round that one. Behind slits it moves the whole pattern to one side." }),
};

/** Where the paths and the arrows go, and where a place and a time stand among the paths: space upwards, time to the right. */
function plan({ frame: { kind }, w, h, room = 0 }) {
  const small = w < 620;
  const stacked = w < 1.2 * h;
  const bottom = h - 24 - room;
  const gutter = small ? 14 : Math.min(44, 0.04 * w);
  const space = stacked ? { x: gutter, y: 22, w: w - 2 * gutter, h: (bottom - 22) * 0.44 } : { x: gutter, y: 26, w: w * 0.5 - gutter, h: bottom - 26 };
  const plane = stacked ? { x: gutter, y: space.y + space.h + 46, w: w - 2 * gutter, h: bottom - space.y - space.h - 34 } : { x: w * 0.54, y: 26, w: w * 0.46 - gutter, h: bottom - 26 };
  const reach = kind === "random" ? 3.4 : REACH + 0.6;
  return {
    small, space, plane, x: (s) => space.x + 10 + s * (space.w - 20), y: (v) => space.y + space.h / 2 - (v / reach) * (space.h / 2),
    place: (at) => ((space.y + space.h / 2 - at) / (space.h / 2)) * reach,
  };
}
/** The detector can be taken hold of and moved up and down its screen. */
const onDetector = (p, state) => {
  const { x, y } = plan(state);
  return Math.hypot(p.x - x(1), p.y - y(state.params.detector)) < (p.touch ? 30 : 18);
};
const release = (_, { keep }) => Boolean(delete keep.held);
const hand = {
  down(p, state) {
    if (!onDetector(p, state)) return false;
    state.keep.held = { off: p.y - plan(state).y(state.params.detector) };
    return true;
  },
  move(p, state, view) {
    const { held } = state.keep;
    if (!held) return false;
    const { min, max, step } = params.detector;
    const v = Math.round(plan(state).place(p.y - held.off) / step) * step;
    view.set({ detector: Number(Math.min(Math.max(v, min), max).toFixed(2)) });
    return true;
  },
  up: release,
  cancel: release,
  over(p, state) {
    const on = !p.touch && onDetector(p, state);
    if (on === Boolean(state.keep.over)) return false;
    state.keep.over = on;
    return true;
  },
  leave(_, { keep }) {
    if (!keep.over) return false;
    keep.over = false;
    return true;
  },
};

export default define({
  name: "path-integral",
  title: "Path integral",
  line: "Every path adds an arrow. Most of them cancel, and what is left is the answer.",
  thumb: { from: 1, to: 1200, log: true, hold: 1 },
  params,
  // One choice had both the wall and the kinks once, and random paths had 6 kinks to start with.
  former: { paths: { open: { sum: "one", wall: "none" }, one: { sum: "one", wall: "one" }, two: { sum: "one", wall: "two" }, wild: { sum: "many", wall: "none", kinks: 6 } } },
  clock: { unit: "paths or slices", step: 1, rest: 2.5, pace: (p, run) => (p.sum === "many" ? p.rate : p.sum === "infinite" ? 60 : run.end / 7) },
  still: (p) => (random(p) ? 600 : 1e6),
  simulate: (p, { random: chance }) => {
    const run = random(p) ? new RandomPaths(p, { random: chance }) : sliced(p) ? new Slices(p) : new KinkSum(p);
    // What makes no difference to the paths, or only to how far it goes, is taken without a new start.
    run.set = (now, changed) => {
      if (!changed.every((k) => ["rate", "lines"].includes(k) || (k === "slices" && sliced(now)) || (params[k]?.when && !params[k].when(now)))) return false;
      run.drawn = now.lines;
      if (sliced(now)) run.most(now.slices);
      return true;
    };
    return run;
  },
  readings: ({ n, sum, goal, brightness, mean, limit, off }) => ({ n, re: sum[0], im: sum[1], goal: goal ? Math.hypot(...goal) : null, brightness: brightness ?? null, mean: mean ?? null, limit: limit ?? null, off: off ?? null }),

  pictures: {
    stage: canvas(draw, { hand, label: "Paths from a source to a detector, coloured by phase, and beside them the arrows that they add, laid end to end. The detector can be dragged up and down." }),
    chart: canvas(chart, { label: "What the sum comes to" }),
  },

  words: [STORY, "Each path adds an arrow of one length. Its direction is the path's action divided by ħ, and its colour shows that direction. The arrow from start to end of the chain is the amplitude, and its square is the chance of arriving.", "Drag the detector up or down its screen to ask about another place."],
  tell: (f, p) => (sliced(p) ? tellSlices(f) : !random(p) ? tellKink(f, p) : weighed(p) ? tellWeights(f, p) : p.sum === "infinite" ? tellInfinite(f) : tellMany(f, p)),
  leavesOut: "The particle has no spin, is slow against light and moves in one dimension across the way to the wall. Source and detector are points, and the wall only stops paths, all at one moment.",
  notes: [
    ["Why the integral settles and a random sum hardly does", "For any number of kinks the sum over all paths is a definite number, and with more kinks it tends to the exact answer. Exact slices show that. But this number is what little is left where nearly everything cancels. Paths picked at random have to find it under the scatter of chance, which shrinks only as one over the root of their number, while the part that is left shrinks by a constant factor with every kink. So a random sum does settle for any number of kinks, only ever later, and in the limit never."],
    ["Many kinks", `Paths are drawn at random with probability falling as $e$ to the minus extra action over ħ, and each still adds an arrow of length 1. With $K$ kinks and the usual spread the mean arrow has length 2 to the power $-K/4$, so the number of paths you need doubles with every 2 kinks more. The lab starts with ${params.kinks.value}: enough for a jagged path, and few enough for the arrow to show within a second or two.`],
    ["Infinite kinks", `The limit is a path that is jagged however closely you look, the path of a Brownian particle. The lab cuts such paths off at ${count(CUT)} kinks, which is as fine as a screen can show, and the magnifier goes on putting in kinks where a random walk would have them. This is a picture of the limit and not a calculation of it. In real time there is no rule for picking paths with infinitely many kinks and arrows of length 1 whose mean is the propagator. The integral is therefore worked out for $K$ kinks first, and only the result is taken to the limit.`],
    ["Exact slices", "Time is cut into equal slices, with a kink between each two. The integrals over the places of all the kinks are Gaussian, so they are done exactly and no path is drawn. For a free particle this gives the exact propagator with any number of slices, and there is nothing to settle. So a trap pulls the particle towards the middle here, with the potential $\\tfrac12\\omega^2x^2$. Within a slice its action is only roughly right, and the error falls as one over the square of the number of slices. The colours show, at each kink, the sum of all paths that pass there. Where neighbouring places cancel, they fade."],
    ["Imaginary time", "Put $-i\\tau$ for the time, and the arrow $e$ to the $i$ action over ħ becomes a positive weight, $e$ to the minus action over ħ. Paths are now drawn as often as their weight says. Nothing cancels, and the mean converges as fast with infinitely many kinks as with one. But it converges to the answer to another question: how a cloud spreads by diffusion. Through two slits it is a plain sum of two hills, without fringes. Getting from there back to real time is hard, because small errors grow without bound on the way. A steady force is left out here."],
    ["What is added up with one kink", "Source and detector are points, 2 units of time apart, for a particle with mass 1. A path runs straight to its kink at half time and straight on. For a free particle the kinks at one moment already give the exact propagator, once all of them are counted. Here they stop 4 units out, and the sum circles the exact value ever closer, with an error that falls as one over the reach."],
    ["The slits", "Motion towards the wall is taken as steady, so all paths cross it at half time. The wall stops every path that misses a slit, and nothing else about it matters. A random path has one of its kinks at the wall, at a place drawn evenly over the slits, and zigzags before and after it. The zigzags shorten the mean arrow by a factor that is known, the same for the whole screen, and the pattern is told with that factor taken out. Each path also counts for every other place on the screen, by turning its second half there. Feynman set the method out in Reviews of Modern Physics 20, 367 (1948)."],
    ["A force", "A steady force $F$ can be set among the advanced settings. For it too the kinks at one moment give the exact propagator, if each piece between them is the parabola that a particle takes there. Its size at the detector is that of a free particle: a force moves the pattern and does not blur it."],
  ],
});

/** A number of paths, given its logarithm, as people read it. */
const paths = (log) => (log < 9 ? count(Math.ceil(10 ** log)) : `about ${power(Math.round(log))}`);
const off = (share) => (share < 1e-9 ? "nothing" : share >= 9.995 ? "more than 10 times" : `${(100 * share).toFixed(share < 0.01 ? 2 : share < 0.1 ? 1 : 0)}%`);
const share = (v) => (v > 1 ? `${count(Math.round(100 * v))}%` : percent(v));

function tellKink(f, p) {
  const size = Math.hypot(...f.sum);
  const away = Math.hypot(f.sum[0] - f.whole[0], f.sum[1] - f.whole[1]);
  const walled = p.wall !== "none";
  return {
    story: walled
      ? p.wall === "two"
        ? "Only paths through the slits count. Each slit bends its own piece of chain, and whether the two pieces point the same way or fold back on each other decides if the detector sits in a bright or a dark band. The double slit lab shows the same thing as a wave."
        : "Only paths through the slit count. A slit narrower than the zone passes a short, nearly straight piece of the chain, so the light spreads almost evenly. That is diffraction."
      : p.hbar < 0.15
        ? "With a small ħ the arrows spin fast, and all but the paths hugging the straight one cancel. That is the classical limit: the straight path wins because its neighbours agree with it, and not because the others are left out."
        : "Near the straight path the action hardly changes, so the arrows line up and carry the sum. Further out they spin and curl into the two spirals, which add nothing but a wobble.",
    figure: walled ? [percent(size * size), "of the brightness without a wall"] : [size.toFixed(3), "of the exact propagator's length"],
    key: walled ? "Brightness along the screen, from the closed form. Dot: the detector, from the arrows added so far." : "Length of the sum as the kinks reach further from the straight path. Dashed: the exact propagator.",
    rows: [
      ["Paths added", `${count(f.n)} of ${count(f.end)}`],
      ["Off from the exact propagator by", walled ? null : `${(100 * away).toFixed(1)}%`],
      ["Closed form for these slits", walled ? percent(f.brightness) : null],
      ["Zone the arrows agree in", `${two(f.zone)} either side`],
    ],
  };
}

function tellMany(f, p) {
  const walled = Boolean(f.openings);
  const dark = walled && f.brightness < 1e-5;
  const jagged = p.kinks < 5
    ? "With few kinks most random paths stay near the straight one, their arrows nearly agree, and the chain marches off in one direction."
    : p.kinks < 13
      ? "Every path is a zigzag drawn at random. The more kinks it has, the more ways to add action, so the arrows agree less, and the chain staggers. The average is still there, and it takes more paths to see it."
      : "Now almost every arrow is cancelled by another. What survives is far smaller than the scatter, so the chain looks like a drunkard's walk. It does settle in the end, but this is why nobody computes real-time path integrals by drawing paths at random.";
  return {
    story: walled
      ? `${p.kinks < 13 ? "Every path is a zigzag drawn at random that gets through the wall somewhere in " : "With so many kinks the arrows of random paths nearly all cancel, also those of paths through "}${p.wall === "two" ? "one of the slits. Out of their arrows the fringes grow, and at first they drown in the scatter of chance." : "the slit. Their arrows add up to the broad patch of light that a single slit gives, once the scatter of chance is averaged out."} Each two kinks more take twice as many paths.`
      : jagged,
    figure: walled
      ? [f.n && f.give < 1 ? share(f.came) : "–", `of the brightness without a wall, from ${count(f.n)} paths`]
      : [f.n ? f.mean.toFixed(3) : "–", `mean arrow, from ${count(f.n)} paths`],
    key: walled
      ? "Solid: brightness along the screen, from the paths so far. Dashed: the closed form. Dot: the detector."
      : "Solid: length of the mean arrow. Dashed: what it tends to. Thin: the scatter you expect from chance alone.",
    rows: walled
      ? [["Closed form for these slits", percent(f.brightness)], ["Give or take, by chance", f.n ? share(f.give) : "–"], ["Mean arrow", f.n ? f.mean.toFixed(3) : "–"], ["It tends to", f.limit.toFixed(3)], ["Paths needed to see it at 3 to 1", dark ? "no number, it is dark here" : paths(f.need)]]
      : [["It tends to", f.limit.toFixed(3)], ["Off from that by", f.n ? off(f.off / f.limit) : "–"], ["Scatter from chance", f.chance.toFixed(3)], ["Paths needed to see it at 3 to 1", paths(f.need)]],
  };
}

function tellInfinite(f) {
  return {
    story: `Fully random paths, jagged however closely you look. Each arrow points anywhere, so the chain only wanders and never finds the ${f.openings ? "pattern" : "answer"}. This is a picture of the limit and not a calculation: the paths are cut off at ${count(CUT)} kinks to be drawn, and even there it would take ${paths(f.need)} of them to see the mean. More kinks need more still, and in the limit no number is enough.`,
    figure: [f.n ? f.mean.toFixed(3) : "–", `mean arrow, from ${count(f.n)} paths`],
    key: f.openings ? "Dashed: the exact brightness along the screen, from the closed form. These paths would never show it." : "Solid: length of the mean arrow. It follows the thin line, the scatter of chance, down to nothing.",
    rows: [["Scatter from chance", f.chance.toFixed(3)], ["Kinks drawn", count(f.kinks)], ["Mean arrow at so many kinks", `about ${power(Math.round((Math.log10(9) - f.need) / 2))}`], ["Paths needed to see it at 3 to 1", paths(f.need)], ["Closed form for these slits", f.openings ? percent(f.brightness) : null]],
  };
}

function tellWeights(f, p) {
  const jagged = p.sum === "infinite" ? "Infinitely many kinks are no trouble here: " : "";
  return {
    story: f.openings
      ? `In imaginary time a path has a weight in place of an arrow, and weights never cancel. ${jagged}${jagged ? "the" : "The"} sum of random paths settles quickly. But ${p.wall === "two" ? "without arrows there are no fringes. The two slits simply add up" : "this is how a cloud spreads through a gap by diffusion, and not a wave"}, so this is the answer to another question than in real time.`
      : `In imaginary time a path has a weight in place of an arrow. The paths are drawn as often as their weights say, so each counts the same and nothing cancels. ${jagged}${jagged ? "the" : "The"} paths are those of a particle that diffuses from the source to the detector, and their cloud settles on the exact curve. It is not the amplitude in real time.`,
    figure: f.openings ? [f.n ? percent(f.came) : "–", `of the sum without a wall, from ${count(f.n)} paths`] : [f.n > 1 ? f.middle.width.toFixed(3) : "–", `width of the cloud halfway, from ${count(f.n)} paths`],
    key: f.openings ? "Solid: the sum along the screen, from the paths so far. Dashed: the exact one. Dot: the detector." : "Bars: where the paths are at half time. Solid: the exact curve.",
    rows: f.openings
      ? [["Exact", percent(f.brightness)], ["Give or take, by chance", f.n > 1 ? percent(f.give) : "–"], ["Mean weight", f.n ? f.mean.toFixed(3) : "–"]]
      : [["Exact", f.middle.sigma.toFixed(3)], ["Arrows that cancel", "none"], ["Kinks in each path", count(f.kinks)]],
  };
}

function tellSlices(f) {
  const slices = `${count(f.n)} ${f.n === 1 ? "slice" : "slices"}`;
  return {
    story: f.trap
      ? `Here nothing is left to chance: all places of all ${f.n === 1 ? "kinks" : `${count(f.n - 1)} kinks`} are added up exactly. Cut time finer and the sum settles on the exact answer${f.openings ? ", and with it the whole pattern on the screen" : ""}. Twice as many slices make the error four times smaller. This is the sense in which a path integral settles.`
      : "Without a trap the sum is exact with any number of slices, even with one, because two free propagators in a row make a free propagator. There is nothing to settle. Turn the trap on to see it happen.",
    figure: f.openings ? [percent(f.sum[0] ** 2 + f.sum[1] ** 2), `of the brightness without wall and trap, with ${slices}`] : [Math.hypot(...f.sum).toFixed(3), `of the free propagator's length, with ${slices}`],
    key: f.openings ? "Solid: brightness along the screen with so many slices. Dashed: the exact one. Dot: the detector." : "How far the sum is from the exact arrow, against the number of slices. Thin: one over its square. Both scales go by powers.",
    rows: [["Exact", f.openings ? percent(f.brightness) : Math.sqrt(f.brightness).toFixed(3)], ["Off from the exact arrow by", off(f.share)], ["Kinks added over", count(f.n - 1)]],
  };
}

const tint = ([x, y]) => css(phaseColour(x, y));
/** Darker on paper, so that thin coloured lines still show. */
const ink = (arrow, theme) => (theme.light ? css(phaseColour(...arrow), 0.62) : tint(arrow));

function draw(c, state) {
  const { frame, params: p, theme, keep, hands } = state;
  const { small, space, plane, x, y } = plan(state);
  const { kind } = frame;
  const even = (points) => points.map((v, j) => [x(j / (points.length - 1)), y(v)]);
  c.save();
  c.beginPath();
  c.rect(space.x, space.y, space.w, space.h);
  c.clip();
  if (kind === "one") {
    c.fillStyle = theme.veil(0.13);
    c.beginPath();
    const [up, down] = frame.edges.map(even);
    [...up, ...down.reverse()].forEach((at, i) => c[i ? "lineTo" : "moveTo"](...at));
    c.closePath();
    c.fill();
  }
  if (kind === "slices") columns(c, { frame, theme, keep, x, space });
  else {
    const strong = kind === "one" ? 0.75 : frame.infinite ? 0.45 : 0.55;
    c.globalAlpha = strong;
    for (const { points, arrow } of frame.lines) {
      if (frame.imaginary) c.globalAlpha = strong * (0.15 + 0.85 * arrow[0]); // a path of little weight is faint
      polyline(c, kind === "one" ? even(points) : points.map((v, j) => [x(frame.times[j]), y(v)]), ink(arrow, theme), 1);
    }
    c.globalAlpha = 1;
  }
  const { lens } = frame;
  if (lens) polyline(c, lens.path.map((v, j) => [x(frame.times[j]), y(v)]), theme.strong, 1.2);
  else if (frame.straight) polyline(c, even(frame.straight), kind === "slices" ? theme.soft : theme.strong, 2, [6, 5]);
  if (frame.cut) {
    polyline(c, even(frame.cut), theme.strong, 2);
    if (frame.n <= 32) for (const at of even(frame.cut).slice(1, -1)) disc(c, ...at, 3, theme.strong);
  }
  if (frame.openings) {
    const edges = [-REACH - 1, ...frame.openings.flat(), REACH + 1];
    for (let i = 0; i < edges.length; i += 2) polyline(c, [[x(0.5), y(edges[i])], [x(0.5), y(edges[i + 1])]], theme.soft, 5);
  }
  c.restore();
  if (lens) magnify(c, { lens, theme, x, y, space, down: p.detector >= 0 });
  disc(c, x(0), y(0), 6, theme.strong);
  disc(c, x(1), y(p.detector), 6, theme.paper, theme.strong, 2.5);
  if (hands) { // it can be dragged
    const held = keep.over || keep.held;
    for (const way of [-1, 1]) polyline(c, [-5, 0, 5].map((v) => [x(1) + v, y(p.detector) + way * (v ? 11 : 16)]), held ? theme.strong : theme.soft, held ? 2 : 1.5);
  }
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.soft;
  const under = space.y + space.h + 14;
  c.fillText("source", space.x, under);
  c.textAlign = "center";
  c.fillText(frame.openings ? "wall" : kind === "one" ? "kink" : "time →", x(0.5), under);
  c.textAlign = "right";
  c.fillText("detector", space.x + space.w, under);
  c.textAlign = "left";
  const paths = kind === "one" ? "Paths, in space and time" : kind === "slices" ? `All paths, cut into ${count(frame.n)} ${frame.n === 1 ? "slice" : "slices"}` : `The last ${count(frame.lines.length)} paths${frame.infinite ? `, cut off at ${count(CUT)} kinks` : ""}`;
  c.fillText(paths, space.x, space.y - 9);
  c.fillText(kind === "slices" ? "Their sum, with more and more slices" : frame.imaginary ? "Their weights, end to end" : "Their arrows, end to end", plane.x, plane.y - 9);
  if (kind === "slices") settling(c, { frame, theme, plane });
  else chained(c, { frame, theme, plane, small });
}

/** The chain of arrows in the complex plane. */
function chained(c, { frame, theme, plane, small }) {
  const { chain, kind } = frame;
  const drawn = kind === "random";
  const goal = drawn ? [frame.expected[0] * frame.n, frame.expected[1] * frame.n] : frame.whole;
  let fit;
  if (drawn) {
    const [px, py] = [chain.map((p) => p[0]), chain.map((p) => p[1])];
    fit = { x0: Math.min(...px, 0, goal[0]), x1: Math.max(...px, 1, goal[0]), y0: Math.min(...py, 0, goal[1]), y1: Math.max(...py, 1, goal[1]) };
  } else {
    // Centred on the middle of the propagator, and with room for the spirals round both of its ends.
    const [mx, my] = [goal[0] / 2, goal[1] / 2];
    fit = { x0: mx - 0.86, x1: mx + 0.86, y0: my - 0.86, y1: my + 0.86 };
  }
  const scale = Math.min((plane.w - 16) / (fit.x1 - fit.x0), (plane.h - 16) / (fit.y1 - fit.y0));
  // Kinks are added outwards from the middle, so the chain grows at both ends and its middle stays put.
  const from = drawn ? [0, 0] : [(goal[0] - frame.sum[0]) / 2, (goal[1] - frame.sum[1]) / 2];
  const at = ([px, py]) => [plane.x + plane.w / 2 + (px + from[0] - (fit.x0 + fit.x1) / 2) * scale, plane.y + plane.h / 2 - (py + from[1] - (fit.y0 + fit.y1) / 2) * scale];
  const fixed = ([px, py]) => at([px - from[0], py - from[1]]);
  polyline(c, [fixed([0, 0]), fixed(goal)], theme.soft, 1.5, [5, 5]);
  c.lineCap = "round";
  for (let i = 1; i < chain.length; i++) polyline(c, [at(chain[i - 1]), at(chain[i])], ink([chain[i][0] - chain[i - 1][0], chain[i][1] - chain[i - 1][1]], theme), small ? 2 : 2.5);
  c.lineCap = "butt";
  if (frame.n) pointer(c, at([0, 0]), at(frame.sum), theme.strong);
}

/** One infinite path under a magnifier that goes ever closer, in the corner that the paths leave free. `closer` is how much, in time. */
function magnify(c, { lens, theme, x, y, space, down }) {
  const [wide, tall] = [Math.min(0.46 * space.w, 300), Math.min(0.33 * space.h, 170)];
  const box = { x: space.x + space.w - wide - 4, y: down ? space.y + space.h - tall - 4 : space.y + 4 };
  // The piece that shows, on the path.
  const [half, high] = [Math.max(lens.size[0] * (space.w - 20), 4), Math.max(y(0) - y(lens.size[1]), 4)];
  const [px, py] = [x(lens.at[0]), y(lens.at[1])];
  const near = down ? box.y : box.y + tall;
  for (const [a, b] of [[px - half, box.x], [px + half, box.x + wide]]) polyline(c, [[a, py + (down ? high : -high)], [b, near]], theme.rule, 1);
  c.strokeStyle = theme.soft;
  c.lineWidth = 1;
  c.strokeRect(px - half, py - high, 2 * half, 2 * high);
  c.fillStyle = theme.paper;
  c.fillRect(box.x, box.y, wide, tall);
  c.save();
  c.beginPath();
  c.rect(box.x, box.y, wide, tall);
  c.clip();
  const words = 18;
  polyline(c, lens.points.map(([s, v]) => [box.x + (wide * (1 + s)) / 2, box.y + ((tall - words) * (1 - v)) / 2]), theme.strong, 1.2);
  c.restore();
  c.strokeRect(box.x, box.y, wide, tall);
  c.font = `12px ${SANS}`;
  c.fillStyle = theme.soft;
  c.textAlign = "center";
  c.fillText(`${closer(lens.closer)} times closer`, box.x + wide / 2, box.y + tall - 6);
  c.textAlign = "left";
}
/** Two figures of a number that can get long. */
const closer = (v) => {
  const n = Number(v.toPrecision(2));
  const [size, word] = [[1e12, " trillion"], [1e9, " billion"], [1e6, " million"]].find(([s]) => n >= s) ?? [1, ""];
  return `${count(n / size)}${word}`;
};

/** At each kink the sum of all paths through each place, as a colour that fades where neighbours cancel. */
function columns(c, { frame, theme, keep, x, space }) {
  const { map, n } = frame;
  if (!map) return;
  const { rows } = MAP;
  // Bars at most 26 points wide, with a gap between each and the next.
  const column = n < 14 ? 25 : 5;
  const bar = Math.min(0.6, (26 * n) / space.w) * column;
  const width = (n - 1) * column;
  pixels(c, {
    width, height: rows, at: [x(0.5 / n), space.y, x(1 - 0.5 / n) - x(0.5 / n), space.h], keep,
    fill: (out) => {
      for (let j = 0; j < n - 1; j++) {
        for (let r = 0; r < rows; r++) {
          const [re, im] = [map.re[j * rows + r], map.im[j * rows + r]];
          const size = Math.min(Math.hypot(re, im), 1);
          const colour = phaseColour(re, im).map((v, i) => theme.ground[i] + size * ((theme.light ? 0.62 : 1) * v - theme.ground[i]));
          for (let i = 0; i < column; i++) {
            const at = Math.abs(2 * i + 1 - column) > bar ? theme.ground : colour;
            const q = 4 * (r * width + j * column + i);
            for (let k = 0; k < 3; k++) out[q + k] = 255 * Math.min(Math.max(at[k], 0), 1) ** (1 / 2.2);
            out[q + 3] = 255;
          }
        }
      }
    },
  });
}

/** The whole sum as one arrow, where it was with fewer slices, and the exact one. */
function settling(c, { frame, theme, plane }) {
  const { past, goal, sum } = frame;
  const all = [[0, 0], goal, ...past.map(([, re, im]) => [re, im])];
  const span = (i) => [Math.min(...all.map((p) => p[i])), Math.max(...all.map((p) => p[i]))];
  const [[x0, x1], [y0, y1]] = [span(0), span(1)];
  const scale = Math.min((plane.w - 60) / Math.max(x1 - x0, 1e-3), (plane.h - 50) / Math.max(y1 - y0, 1e-3));
  const at = ([re, im]) => [plane.x + plane.w / 2 + (re - (x0 + x1) / 2) * scale, plane.y + plane.h / 2 - (im - (y0 + y1) / 2) * scale];
  polyline(c, past.map(([, re, im]) => at([re, im])), theme.rule, 1.5);
  c.font = `12px ${SANS}`;
  const to = at(goal);
  let last = null;
  for (const [n, re, im] of past) {
    const [px, py] = at([re, im]);
    disc(c, px, py, 3.5, ink([re, im], theme));
    if ((!last || Math.hypot(px - last[0], py - last[1]) > 26) && Math.hypot(px - to[0], py - to[1]) > 20) { // a number where there is room for it
      last = [px, py];
      c.fillStyle = theme.soft;
      c.fillText(String(n), px + 7, py - 6);
    }
  }
  pointer(c, at([0, 0]), at(sum), ink(sum, theme));
  polyline(c, [at([0, 0]), to], theme.strong, 1.5, [5, 5]);
  disc(c, ...to, 6, null, theme.strong, 1.5);
}

/** An arrow from one place to another. */
function pointer(c, [x0, y0], [x1, y1], style) {
  const length = Math.hypot(x1 - x0, y1 - y0);
  if (length < 2) return;
  const [ux, uy] = [(x1 - x0) / length, (y1 - y0) / length];
  const head = Math.min(13, 0.5 * length);
  polyline(c, [[x0, y0], [x1 - ux * head * 0.8, y1 - uy * head * 0.8]], style, 3);
  c.beginPath();
  c.moveTo(x1, y1);
  c.lineTo(x1 - ux * head - uy * head * 0.45, y1 - uy * head + ux * head * 0.45);
  c.lineTo(x1 - ux * head + uy * head * 0.45, y1 - uy * head - ux * head * 0.45);
  c.closePath();
  c.fillStyle = style;
  c.fill();
}

function chart(c, { frame, params: p, w, h, theme }) {
  const base = h - 2;
  polyline(c, [[0, base], [w, base]], theme.rule, 1);
  const along = (b) => ((b + REACH) / (2 * REACH)) * w;
  if (frame.pattern) {
    const top = Math.max(...frame.pattern.map((q) => q[1]), 1e-6) * (frame.guess ? 1.3 : 1.12);
    const y = (v) => base - Math.min(v / top, 1) * (h - 10);
    const curve = (points, ...style) => polyline(c, points.map(([b, v]) => [along(b), y(v)]), ...style);
    if (frame.kind === "one") curve(frame.pattern, theme.strong, 2);
    else {
      if (frame.guess) curve(frame.guess, theme.strong, 2);
      curve(frame.pattern, theme.soft, 1.5, [5, 5]);
    }
    const here = frame.kind === "random" ? (frame.guess ? frame.came * frame.seen : null) : frame.sum[0] ** 2 + frame.sum[1] ** 2;
    if (here !== null) disc(c, along(p.detector), y(here), 5, theme.paper, theme.strong, 2);
    return;
  }
  if (frame.kind === "slices") {
    const all = frame.past.filter(([, , , v]) => v > 1e-12);
    if (!all.length) return;
    const [most, least] = [Math.log10(Math.max(...all.map((q) => q[3]))) + 0.15, Math.log10(all.at(-1)[3]) - 0.3];
    const last = Math.max(Math.log10(frame.end), 0.3);
    const [x, y] = [(n) => 6 + (Math.log10(n) / last) * (w - 12), (v) => base - 4 - ((Math.log10(v) - least) / (most - least)) * (h - 12)];
    const [n, , , v] = all.at(-1);
    c.save();
    c.beginPath();
    c.rect(0, 0, w, h);
    c.clip();
    polyline(c, [1, frame.end].map((m) => [x(m), y(v * (n / m) ** 2)]), theme.bar, 1.5);
    c.restore();
    for (const [m, , , e] of all) disc(c, x(m), y(e), 3, theme.strong);
    return;
  }
  if (frame.middle) {
    const { bins, mean, sigma } = frame.middle;
    const wide = (2 * REACH) / bins.length;
    const exact = (v) => Math.exp(-(((v - mean) / sigma) ** 2) / 2) / (sigma * Math.sqrt(2 * Math.PI));
    const top = 1.35 * exact(mean);
    const y = (v) => base - Math.min(v / top, 1) * (h - 6);
    c.fillStyle = theme.bar;
    bins.forEach((v, i) => v && c.fillRect(along(-REACH + i * wide) + 0.5, y(v / frame.n / wide), Math.max((w * wide) / (2 * REACH) - 1, 1), base - y(v / frame.n / wide)));
    polyline(c, Array.from({ length: 241 }, (_, i) => -REACH + (i * REACH) / 120).map((v) => [along(v), y(exact(v))]), theme.strong, 2);
    return;
  }
  if (frame.kind === "random") {
    if (!frame.trace.length) return;
    const decades = Math.max(2, Math.log10(Math.max(frame.n, 1)));
    const [x, y] = [(n) => (Math.log10(n) / decades) * w, (v) => base - Math.min(v, 1) * (h - 8)];
    polyline(c, Array.from({ length: 61 }, (_, i) => 10 ** ((i / 60) * decades)).map((n) => [x(n), y(1 / Math.sqrt(n))]), theme.bar, 1.5);
    if (!frame.infinite) polyline(c, [[0, y(frame.limit)], [w, y(frame.limit)]], theme.soft, 1.5, [5, 5]);
    polyline(c, [...frame.trace, [frame.n, frame.mean]].map(([n, v]) => [x(n), y(v)]), theme.strong, 2);
    return;
  }
  const [x, y] = [(r) => (r / REACH) * w, (v) => base - (v / 1.45) * (h - 6)];
  polyline(c, [[0, y(1)], [w, y(1)]], theme.soft, 1.5, [5, 5]);
  polyline(c, frame.trace.map(([r, v]) => [x(r), y(v)]), theme.strong, 2);
}
