// Six ways in which one clock can live through two amounts of time, for demos/reference-frames.js. Each scheme is worked out as its paper has
// it, and gives the same few things: how far one hand is ahead of the other, and what that leaves of a fringe.
// parts/clock-picture.js draws them.

const C = 299792458; // m/s, exact
const PLANCK = 6.62607015e-34; // J s, exact
const U = 1.6605390689e-27; // kg
const EARTH = 6.371e6; // m, its mean radius
const G = 9.81; // m/s²
const TURN = 2 * Math.PI;

/** What ticks: the frequency between its two levels in Hz, and its mass in atomic units. */
export const CLOCKS = {
  strontium: { name: "Strontium", hertz: 429228004229873, mass: 86.9089 }, // ¹S₀ to ³P₀ of ⁸⁷Sr
  helium: { name: "Helium", hertz: 192510702148720, mass: 4.0026 }, // 2³S₁ to 2¹S₀ of ⁴He
  thorium: { name: "Thorium nucleus", hertz: 2020407384335000, mass: 229.0318 }, // the isomer of ²²⁹Th
  caesium: { name: "Caesium", hertz: 9192631770, mass: 132.9055 }, // what a second is made of
};
const YTTERBIUM = 518295836590863; // Hz, ¹S₀ to ³P₀ of ¹⁷¹Yb
const ALUMINIUM = { hertz: 1121015393207859, mass: 26.9815 }; // ¹S₀ to ³P₀ of ²⁷Al⁺
const MAGIC = 1.5e7; // 1/m, one step of momentum from two photons of 813 nm, as the paper on the twins has it
const FLIGHT = 2; // seconds that the falling clock's two paths are apart
const LIGHT = 375e12; // Hz, of the photon

/** The frequencies of `n` parts against the first one's: spread evenly between a half and one and a half, in an order that never repeats. */
export const rates = (n) => Array.from({ length: n }, (_, i) => (i ? 0.5 + ((i * (Math.sqrt(5) - 1)) / 2 + 0.5) % 1 : 1));

/**
 * ⟨the clock on one path|the clock on the other⟩, where `lead` is how many turns the first part's hand is ahead and `upper` the chance of
 * its upper level. Each part keeps its two energies, so each gives a sum of two phases, and the parts together the product.
 */
export function overlap(lead, { upper = 0.5, each = [1] } = {}) {
  let [re, im] = [1, 0];
  for (const r of each) {
    const angle = TURN * r * lead;
    const [a, b] = [1 - upper + upper * Math.cos(angle), upper * Math.sin(angle)];
    [re, im] = [re * a - im * b, re * b + im * a];
  }
  return { re, im };
}
/** The chance of coming out one way when the lab adds a phase of `x` turns, counted from where an atom in its lower level has its peak. */
export const chance = ({ re, im }, x) => (1 + re * Math.cos(TURN * x) + im * Math.sin(TURN * x)) / 2;

/** The chance of the answer 0 with three places, `x` turns into the beat of the lower two and with the top one's hand ahead by `lead`: each pair beats. */
export const ofThree = (x, lead) => 2 / 3 + (Math.cos(TURN * x) + Math.cos(TURN * (x + lead)) + Math.cos(TURN * (2 * x + lead))) / 9;

const ENDS = [500, 200, 100, 50, 20, 10, 5, 2, 1, 0.5, 0.2, 0.1, 0.05, 0.02];
/** The longest stretch, at most `most`, in which a hand that gains `turns` a second goes round no more than some three times. */
const within = (turns, most) => ENDS.find((s) => s <= most && s * turns <= 3.2) ?? 0.02;

/*
 * A scheme takes the settings and gives
 *   end               seconds that it runs
 *   lead(t)           turns that the hand on path 1 is ahead of the one on path 0 at time t
 *   ahead(t)          the same as a time, in seconds
 *   overlap(t)        what that leaves of the fringe, if the paths are joined at t
 * and the numbers that its words and its picture need.
 */
export const SCHEMES = {
  /** Zych, Costa, Pikovski and Brukner (2011): held at two heights. With many parts, Pikovski and others (2015). */
  held({ tick, height, clocks, upper, gravity }) {
    const { hertz, mass } = CLOCKS[tick];
    const dilation = (gravity * height) / C ** 2; // how much faster the upper clock runs
    const turns = hertz * dilation;
    const given = { upper: upper / 100, each: rates(Math.round(clocks)) };
    return {
      ...given, turns, end: within(turns, 5),
      lead: (t) => turns * t, ahead: (t) => dilation * t, overlap: (t) => overlap(turns * t, given),
      whole: (mass * U * gravity * height) / PLANCK, // turns a second of the whole atom's phase, in its lower level
      gone: turns ? 0.5 / turns : null,
    };
  },
  /** Roura (2020): both paths fall freely, and the clock is started on the way. */
  falling({ tick, gap, start }) {
    const { hertz } = CLOCKS[tick];
    const dilation = (G * gap) / C ** 2;
    const turns = hertz * dilation;
    const apex = FLIGHT / 2;
    // What the lasers that join the paths take back is what a clock started at the top would have gained from there on.
    const left = (t) => (t < start ? 0 : turns * Math.min(t, FLIGHT) - turns * start);
    const total = turns * (apex - start);
    return {
      upper: 0.5, each: [1], turns, start, apex, total, end: FLIGHT,
      lead: left, ahead: (t) => left(t) / hertz, overlap: () => overlap(total), gone: null,
    };
  },
  /** Loriani and others (2019): no height at all, but one twin travels, there and back and there and back. Or both do, in turn. */
  twin({ route, kick, leg }) {
    const { hertz, mass } = CLOCKS.strontium;
    const speed = (kick * PLANCK * MAGIC) / TURN / (mass * U);
    const slow = (speed / C) ** 2 / 2; // of a second, for each second on the way
    const turns = hertz * slow;
    const end = 4 * leg;
    const one = route === "one";
    // Seen from the falling frame: path 0 stays, or takes over from path 1 once that has stopped.
    const moving = (t) => (one ? t : 2 * leg - Math.abs((t % (4 * leg)) - 2 * leg)); // seconds that path 1 has travelled more than path 0
    const lead = (t) => -turns * (one ? t : moving(t));
    return {
      upper: 0.5, each: [1], turns, speed, end,
      lead, ahead: (t) => lead(t) / hertz, overlap: (t) => overlap(lead(t)),
      gone: one ? 0.5 / turns : null,
    };
  },
  /** Covey, Pikovski and Borregaard (2025): one clock shared by three places, one above the other. The bend of gravity shows. */
  three({ apart }) {
    const d = 1000 * apart;
    const potential = (r) => G * EARTH ** 2 * (1 / EARTH - 1 / r) / C ** 2; // over c², from the ground up
    // Written out, as the two steps differ by some parts in ten thousand only.
    const first = potential(EARTH + d);
    const bend = (2 * G * EARTH ** 2 * d * d) / (EARTH * (EARTH + d) * (EARTH + 2 * d)) / C ** 2;
    const [turns, beat] = [YTTERBIUM * bend, YTTERBIUM * first];
    return {
      upper: 0.5, each: [1], turns, beat, end: within(turns, 500),
      lead: (t) => -turns * t, ahead: (t) => -bend * t, overlap: (t) => overlap(-turns * t), gone: 0.5 / turns,
    };
  },
  /** Zych, Costa, Pikovski, Ralph and Brukner (2012): a photon in two fibres. Its place is the clock, and that never comes round again. */
  photon({ fibre, rise, pulse }) {
    const dilation = (G * rise) / C ** 2;
    const flight = (1000 * fibre) / C;
    const width = pulse * 1e-15;
    const late = (t) => (dilation * t) / width; // in widths of the pulse
    return {
      upper: 0.5, each: [1], turns: LIGHT * dilation, end: flight, width, flight, cycles: LIGHT * width,
      lead: (t) => LIGHT * dilation * t, late, ahead: (t) => dilation * t, gone: null,
      overlap: (t) => {
        const v = Math.exp(-(late(t) ** 2));
        const angle = TURN * LIGHT * dilation * t;
        return { re: v * Math.cos(angle), im: v * Math.sin(angle) };
      },
    };
  },
  /** Sorci, Foo, Leibfried, Sanner and Pikovski (2026): one ion in one trap, squeezed, so that it has many speeds at once. */
  ion({ squeeze, trap }) {
    const { hertz, mass } = ALUMINIUM;
    const quantum = (PLANCK * trap * 1e6) / (mass * U * C ** 2); // of the trap, against the ion's rest energy
    const turns = (hertz * quantum) / 2; // turns a second of one level's squeezed cloud against the other's
    const wide = Math.cosh(2 * squeeze);
    return {
      upper: 0.5, each: [1], turns, wide, squeeze, end: 500, gone: null,
      lead: (t) => turns * t, ahead: (t) => (quantum / 4) * wide * t,
      // (cosh² r − e^{iφ} sinh² r)^(−1/2) with φ twice the angle between the clouds, less the common shift of the clock.
      overlap: (t) => {
        const x = TURN * turns * t;
        return { re: (wide ** 2 * Math.sin(x) ** 2 + Math.cos(x) ** 2) ** -0.25, im: 0 };
      },
    };
  },
};
export class ClockRun {
  t = 0;
  constructor(params) {
    this.#take(params);
  }
  /** Takes new settings where it stands, so that raising the clock shows at once what the same time does there. */
  set(params, changed) {
    if (changed.some((k) => ["part", "backend", "scheme"].includes(k))) return false;
    this.#take(params);
    this.seek(this.t);
    return true;
  }
  #take(params) {
    this.scheme = params.scheme;
    this.it = SCHEMES[params.scheme](params);
    this.end = this.it.end;
    const size = ({ re, im }) => Math.hypot(re, im);
    this.curve = Array.from({ length: 401 }, (_, i) => size(this.it.overlap((this.end * i) / 400)));
  }
  seek(t) {
    this.t = Math.min(Math.max(t, 0), this.end);
  }
  advance(by) {
    this.seek(this.t + by);
  }
  frame() {
    const { t, end, scheme, it, curve } = this;
    const z = it.overlap(t);
    // What a picture and the words need of the scheme, as plain numbers.
    const own = Object.fromEntries(Object.entries(it).filter(([, v]) => typeof v !== "function" && v !== undefined));
    return { ...own, part: "clock", scheme, t, end, lead: it.lead(t), ahead: it.ahead(t), last: it.lead(end), overlap: z, contrast: Math.hypot(z.re, z.im), curve };
  }
}
export const readings = ({ contrast, lead, ahead }) => ({ contrast, distinguishability: Math.sqrt(Math.max(1 - contrast ** 2, 0)), turnsAhead: lead, secondsAhead: ahead });

// --- Words ------------------------------------------------------------------------------------------------------------------------
const UP = [..."⁰¹²³⁴⁵⁶⁷⁸⁹"];
const raised = (n) => (n < 0 ? "⁻" : "") + [...String(Math.abs(n))].map((d) => UP[d]).join("");
/** Three figures, as a plain number or with a power of ten. */
const figures = (v) => {
  if (v === 0) return "0";
  const e = Math.floor(Math.log10(Math.abs(v)));
  return e >= -2 && e < 4 ? String(+v.toPrecision(3)) : `${(v / 10 ** e).toFixed(2)} × 10${raised(e)}`;
};
const seconds = (v) => {
  if (Math.abs(v) < 1e-27) return "0 s";
  const [size, unit] = [[1e-15, "fs"], [1e-18, "as"], [1e-21, "zs"]].find(([s]) => Math.abs(v) >= s) ?? [1e-24, "ys"];
  return `${figures(Math.abs(v) / size)} ${unit}`;
};
const turned = (v) => (Math.abs(v) > 1e-9 && Math.abs(v) < 0.995 ? `${figures(Math.abs(v))} of a turn` : `${figures(+Math.abs(v).toFixed(9))} turns`);
const long = (s) => (s < 120 ? `${figures(s)} s` : s < 7200 ? `${figures(s / 60)} minutes` : s < 172800 ? `${figures(s / 3600)} hours` : `${figures(s / 86400)} days`);
const share = (v) => (v > 0.9995 && v < 1 - 1e-12 ? "over 99.9%" : `${(100 * v).toFixed(1)}%`);
const count = (n) => n.toLocaleString("en-AU");
const PAPERS = {
  held: "Zych and others, 2011", falling: "Roura, 2020", twin: "Loriani and others, 2019", three: "Covey, Pikovski and Borregaard, 2025", photon: "Zych and others, 2012", ion: "Sorci and others, 2026",
};

const GONE = 0.03; // a contrast that the words may call none
const STORIES = {
  held({ lead, turns, each, upper, contrast }, { seen }) {
    const mine = seen === "clock";
    const where = mine
      ? "The clock finds itself in one place, with one reading. It is the lab that is at two heights, and the lab's clock that shows two times."
      : "One clock is held at two heights at once, and the upper one runs faster.";
    const turn = lead - Math.floor(lead);
    if (turns === 0) return "Without gravity both heights keep the same time, and nothing fades.";
    if (upper === 0 || upper === 1) return `${where} But with all of it in one level nothing ticks. The fringe only moves, and stays as strong as it was.`;
    if (each.length > 1) return `${where} It has ${count(each.length)} parts, each with a rate of its own. Their hands fan out, and the fringe is only as strong as they still agree.${each.length > 9 && contrast < 0.1 ? " So many rates hardly ever all meet again, so it stays away." : ""}`;
    return `${where} ${lead < 0.02 ? "So far the two hands agree, and the fringe is whole."
      : lead < 0.4 ? "The hands drift apart, and the fringe fades."
      : turn >= 0.4 && turn <= 0.6 && Math.abs(upper - 0.5) > 0.005 ? "The hands point opposite ways, and the fringe is about as weak as it gets. But with more of it in one level than in the other, a look at the clock would tell the two places apart only in part, so some of the fringe stays."
      : contrast < GONE ? `The hands point opposite ways. A look at the ${mine ? "lab's " : ""}clock would tell the two places apart, and that is enough for the fringe to be gone, though nobody looked.`
      : turn >= 0.4 && turn <= 0.6 ? "The hands point nearly opposite ways, and little of the fringe is left."
      : turn > 0.6 ? "With only two levels the hand goes round and meets the other again, and the fringe comes back."
      : "The hands part once more."}`;
  },
  falling({ t, start, apex, end }, { seen }) {
    const when = Math.abs(start - apex) < 0.02 ? "Started at the top it gains nothing in the end" : start < apex ? "The earlier it is started, the more the upper one is ahead in the end" : "Started on the way down, it is the upper one that ends up behind";
    if (seen === "clock") return `Falling along with the atom there is no gravity, and both paths are at rest. But the flash that starts the clock ${Math.abs(start - apex) < 0.02 ? "reaches both places together, since the lab is at rest too just then" : `is not at the same time in both places: the lab is moving past, and what is "now" for the lab is tilted here`}. That tilt is all there is of the redshift.`;
    if (t < start) return "An atom flies up on two paths at once, one above the other. So far it is in one level, so no clock is running yet.";
    if (t < end - 1e-9) return "A flash has started the clock on both paths at the same moment. From here on the upper one gains.";
    return `The lasers that join the paths take back what a clock started at the top would have gained. ${when}, and only comparing two starts shows gravity's slowing of time.`;
  },
  twin({ t, end }, { route }) {
    if (route === "both") return t < end / 2 ? "First one path moves off. No height comes into it: moving alone makes its clock slow." : t < end - 1e-9 ? "Now the other path moves, just as fast, and its clock falls behind in turn." : "Both have moved alike, one after the other. They meet with the same age, so this interferometer sees no slowing of time at all.";
    return "One atom is both twins. On one path it stays, on the other laser kicks send it away and back, and away and back again. The traveller's clock runs slow because it moves, whatever the height.";
  },
  three({ turns, t }) {
    const slip = turns * t;
    return `Three places, evenly spaced, share one clock between them, and nobody knows which has it. Seen by a flash once in each beat of the lower two, the middle clock stands still against the lowest. The top one ${slip < 0.03 ? "will not" : "slips"}, because gravity gets weaker with height: this is the bend of spacetime, not only its slope.`;
  },
  photon: ({ contrast }) => `A photon has no hand, but when it arrives tells the time. In the upper fibre time runs faster, so that half of it gets ahead. ${contrast > 0.9 ? "While the two halves overlap, they make a fringe."
    : contrast > GONE ? "The less the two halves overlap, the more the moment of arrival tells about the fibre, and the fringe fades."
    : "The two halves no longer overlap, so the moment of arrival tells which fibre it was, and the fringe is gone. It will not come back, since a pulse never comes round again."}`,
  ion: ({ contrast }) => `One ion sits in one trap, with no second path and no height. But squeezed as it is, it has many speeds at once, and so many rates of time. Its two levels differ a little in mass, so their clouds turn in the trap at slightly different speeds. ${contrast > 0.9 ? "While they lie on each other, the clock keeps its fringe." : "Where they no longer lie on each other, its motion knows about its clock, and the fringe fades."}`,
};

export function tell(frame, p) {
  const { scheme, contrast, lead, ahead, each, upper, gone, total, turns } = frame;
  const many = each.length > 1;
  const still = upper === 0 || upper === 1;
  const known = share(Math.sqrt(Math.max(1 - contrast ** 2, 0)));
  const rows = {
    held: () => [
      ["The upper clock is ahead by", seconds(ahead)],
      ["Which its hand shows as", still ? null : turned(lead)],
      ["The phase of the whole atom", many ? null : `${figures(frame.whole * frame.t)} turns`],
      ["How well it could tell its places apart, at best", known],
      [Math.abs(upper - 0.5) < 0.005 ? "The fringe is first gone after" : "The fringe is first weakest after", !gone || many || still ? null : `${long(gone)} at ${figures(p.height)} m`],
      [`For ${CLOCKS[p.tick].name.toLowerCase()} that takes`, !gone || many || still ? null : `${figures(gone * p.height)} m × s`],
    ],
    falling: () => [
      ["Ahead by now, seen from the lab", seconds(ahead)],
      ["In the end, against a start at the top", `${total < -1e-12 ? "−" : ""}${seconds(total / CLOCKS[p.tick].hertz)}`],
      ["Shift between the two levels' fringes", `${(total * TURN * 1000).toFixed(2).replace("-", "−")} mrad`],
      ["Each second that it starts earlier adds", `${(turns * TURN * 1000).toPrecision(3)} mrad`],
    ],
    twin: () => [
      ["The traveller is behind by", seconds(ahead)],
      ["Which its hand shows as", turned(lead)],
      ["Speed on the way", `${figures(frame.speed)} m/s`],
      ["Furthest apart", `${figures(frame.speed * p.leg)} m`],
    ],
    three: () => [
      ["Beat of two neighbours", `${figures(frame.beat)} Hz`],
      ["The upper pair's beat is slower by", `${figures(turns)} Hz`],
      ["The top clock has slipped by", turned(lead)],
      ["The beat is first gone after", long(gone)],
    ],
    photon: () => [
      ["The upper half is ahead by", seconds(ahead)],
      ["In widths of the pulse", figures(+(ahead / frame.width).toFixed(3))],
      ["How well it could tell the fibres apart, at best", known],
      ["Time in the fibre", `${figures(frame.flight * 1000)} ms`],
    ],
    ion: () => [
      ["The two clouds have turned apart by", `${figures(+(360 * lead).toFixed(3))}°`],
      ["Each cloud is longer than it is wide by", `${figures(Math.exp(2 * frame.squeeze))} times`],
      ["How well its motion could tell its levels apart, at best", known],
      ["They first lie on each other again after", long(0.5 / turns)],
    ],
  }[scheme]();
  return {
    story: STORIES[scheme](frame, p),
    figure: [share(contrast), scheme === "three" ? "strength of the beat" : scheme === "ion" ? "contrast of the clock's fringe" : "contrast of the fringe"],
    bar: { value: contrast, mark: null },
    key: scheme === "three" ? "Chance of one of the three answers, over three beats of two neighbours."
      : `Chance of coming out one way, against the phase that the lab adds.${many || still || scheme === "photon" || scheme === "ion" ? "" : " Thin lines: atoms found in the lower level, and dashed, in the upper one. Each has a whole fringe. Thick line: all of them."}`,
    rows: [["Scheme of", PAPERS[scheme]], ...rows],
  };
}
