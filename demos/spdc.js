// Where photon pairs come from: a crystal that splits a laser's photons in two, and what turning, heating and poling it does to their directions, their colours and what they share.
// The physics is in js/crystals.js, the runs in parts/spdc.js and the pictures in parts/spdc-view.js.

import { STORY, choice, define, range } from "./kit/define.js";
import { count, percent, signed } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { NONE, SOURCES, Spdc, bellOf, limitsOf, matched, poled, pulsed, typeOf } from "./parts/spdc.js";
import { draw, hand, hue, nm, poles, time } from "./parts/spdc-view.js";
import { crystalStatus } from "./parts/crystal-status.js";

const { PI, abs } = Math;
const only = (...views) => (p) => views.includes(p.show);
const START = SOURCES.bbo1.start;
const rates = (v) => (v >= 1e6 ? `${(v / 1e6).toPrecision(3)} million` : count(Number(v.toPrecision(3))));

/** What there is to say of the crystal as it is, in one or two sentences. */
function tale({ told, joint, twins }, p) {
  const type = typeOf(p);
  if (!told.matched && p.show !== "tuning") {
    return `Now no two colours that add up to the laser's stay in step with it all through the crystal, so what one slice makes the next takes away again, and almost nothing comes out${p.show === "rings" ? ". The picture shows the little there is, brightened" : ""}.`;
  }
  if (p.show === "rings") {
    if (told.angle) {
      return type === "I"
        ? `The laser is ${abs(told.lag) > 0.5 ? "out of step with pairs that go straight on, but in step with pairs that lean to the sides, so they" : "just in step with pairs that go straight on. Other pairs"} come out in cones, one for each colour. The two photons of a pair are always on opposite sides, and the redder one is further out.`
        : type === "II"
          ? "The two photons have different polarisations, so the crystal bends their cones apart. Where the two rings of equal colours cross, nobody can say which photon is which, and there the pairs are entangled."
          : "Poled this way, the crystal lets pairs lean to the sides, in cones.";
    }
    return type === "II" ? "Pairs of these two colours go straight on with the laser. Each colour that is let through has a ring of its own for each polarisation." : "Pairs go straight on with the laser. A little cooler or warmer, and the spot opens to a ring or splits into two colours.";
  }
  if (p.show === "tuning") {
    return poled(p)
      ? "Warmth changes how fast each colour runs through the crystal, and so which pairs stay in step. The flipped domains make up for the rest. The two colours always add up to the laser's photon: as one moves to the blue, the other moves to the red."
      : "The angle between the laser and the crystal's optic axis sets how fast the laser runs, and so which pairs stay in step with it. The two colours always add up to the laser's photon: as one moves to the blue, the other moves to the red.";
  }
  if (p.show === "joint") {
    if (!pulsed(p)) return "The laser has one exact colour, so the two photons' colours add up to it exactly: know one, and you know the other. The pair is entangled in colour. But whoever finds one photon and does not ask for its colour leaves the other in a mixture.";
    return joint.pure > 0.8
      ? `Here the short pulses and the crystal together make a round spot: the colour of one photon tells little about the other's. Find one photon, and the other is in nearly one pure state, ${percent(joint.pure)}.`
      : `Pulses have a spread of colours, so the two no longer have to add up exactly. How far the spot is from round says how much the two still tell of each other. One photon by itself has a purity of ${joint.pure === null ? "nearly nothing" : percent(joint.pure)}.`;
  }
  if (type !== "II") return "Both photons always leave with the same polarisation here. To entangle polarisations, laboratories put two such crystals behind each other, one turned by 90°, or go through one crystal both ways.";
  return twins.alike > 0.9
    ? "Whether the left photon is the one or the other polarisation leaves no trace in time or colour, so both are true at once, and the coincidences follow the entangled state's curve."
    : told.signal && abs(told.signal - told.idler) > told.width
      ? "The two photons have different colours, and each colour goes with one polarisation. That alone tells which is which, so little is left of the entanglement, whatever the delay."
      : "The two polarisations run through the crystal at different speeds, so the arrival times tell which photon is which, and the entanglement is hidden. Another crystal half as long, turned by 90°, takes that trace away.";
}

export default define({
  name: "spdc",
  title: "Photon pairs from a crystal",
  tab: "Photon pairs",
  line: "Turn or heat a crystal until it splits laser light into pairs of photons.",
  shape: "desk",
  modes: "show",
  backends: ["js", "rust", "webgpu"], // for the camera's picture
  thumb: { from: 0, to: 14, seconds: 7, width: 640, hold: 0 },
  groups: [["crystal", "Crystal"], ["laser", "Laser"], ["pairs", "Pairs"]],
  params: {
    show: choice("Large picture", [["rings", "Rings"], ["tuning", "Colours"], ["joint", "Joint spectrum"], ["twins", "Polarisation"]], "rings", { group: "crystal" }),
    source: choice("Crystal", Object.entries(SOURCES).map(([k, v]) => [k, v.words]), "bbo1", { group: "crystal", brings: (v) => ({ ...SOURCES[v].start }) }),
    angle: range("Angle between laser and optic axis", [20, 80, 0.01], START.angle, { group: "crystal", when: (p) => !poled(p), limits: limitsOf("angle"), text: (v) => `${v.toFixed(2)}°` }),
    period: range("Poling period", [3, 48, 0.001], 10, { group: "crystal", when: poled, limits: limitsOf("period"), text: (v) => `${v.toFixed(3)} µm` }),
    temperature: range("Temperature", [20, 200, 0.1], 25, { group: "crystal", when: poled, limits: (p) => [20, SOURCES[p.source].crystal === "mgln" ? 200 : 150], text: (v) => `${v.toFixed(1)} °C` }),
    length: range("Length of the crystal", [0.3, 40, 0.1], START.length, { group: "crystal", log: true, text: (v) => `${v.toFixed(1)} mm` }),
    pump: range("Wavelength of the laser", [340, 840, 0.1], START.pump, { group: "laser", limits: limitsOf("pump"), text: (v) => `${v.toFixed(1)} nm` }),
    pulse: choice("The laser is", [["cw", "Continuous"], ["pulses", "In short pulses"]], "cw", { group: "laser" }),
    bandwidth: range("Its spectrum is as wide as", [0.05, 15, 0.01], START.bandwidth, { group: "laser", log: true, when: pulsed, text: (v) => `${v < 1 ? v.toFixed(2) : v.toFixed(1)} nm` }),
    power: range("Power", [0.1, 500, 0.1], 1, { group: "laser", log: true, text: (v) => `${v < 10 ? v.toFixed(1) : Math.round(v)} mW` }),
    waist: range("Radius of the beam", [20, 1000, 1], 150, { group: "laser", log: true, text: (v) => `${Math.round(v)} µm` }),
    exposure: choice("The camera", [["long", "Long exposure"], ["single", "Photon by photon"]], "long", { group: "pairs", when: only("rings") }),
    paint: choice("Colour shows", [["hue", "Wavelength"], ["polarisation", "Polarisation"]], "hue", { group: "pairs", when: (p) => p.show === "rings" && typeOf(p) === "II" }),
    rate: choice("Pairs shown each second", [[2, "2"], [100, "100"], [2000, "2,000"]], 100, { group: "pairs" }),
    filter: range("Filter before the detectors", [0.5, NONE, 0.1], START.filter, { group: "pairs", log: true, text: (v) => (v >= NONE ? "none" : `${v < 10 ? v.toFixed(1) : Math.round(v)} nm wide`) }),
    compensate: range("Compensator behind the crystal", [0, 100, 1], 50, { group: "pairs", when: (p) => p.show === "twins" && typeOf(p) === "II", text: (v) => `${Math.round(v)}% of its length` }),
    polariser: range("Left polariser", [0, 90, 1], 45, { group: "pairs", when: (p) => p.show === "twins" && typeOf(p) === "II", text: (v) => `${Math.round(v)}°` }),
    tune: choice("What is tuned", [["temperature", "Temperature"], ["period", "Poling period"]], "temperature", { group: "crystal", when: (p) => p.show === "tuning" && poled(p) }),
    profile: choice("Strength along the crystal", [["even", "The same throughout"], ["gauss", "Rises and falls"]], "even", {
      group: "crystal", advanced: true, when: poled, note: "Domains of unlike lengths can make a crystal act weakly at its ends. The side lobes go, and one photon can be purer.",
    }),
    zoom: choice("The camera sees to each side", [["auto", "Enough"], [0.5, "½°"], [1, "1°"], [2, "2°"], [4, "4°"], [8, "8°"], [12, "12°"]], "auto", { group: "pairs", advanced: true, when: only("rings") }),
    detail: choice("How fine the camera's picture is", [["coarse", "Coarse"], ["usual", "Usual"], ["fine", "Fine"]], "usual", { advanced: true, group: "pairs", when: only("rings"), note: "Points of the picture and steps of colour. Nothing else depends on it." }),
    repetition: range("Pulses each second", [1, 1000, 1], 80, { group: "laser", advanced: true, log: true, when: pulsed, text: (v) => `${Math.round(v)} million`, note: "Only for how many pairs a pulse makes." }),
  },
  presets: {
    "A rainbow of cones": { source: "bbo1", ...SOURCES.bbo1.start, show: "rings", exposure: "long" },
    "Two rings that cross": { source: "bbo2", ...SOURCES.bbo2.start, show: "rings", exposure: "long", paint: "polarisation" },
    "Tuned by heat": { source: "ktp0", ...SOURCES.ktp0.start, show: "tuning", tune: "temperature" },
    "Entangled polarisations": { source: "bbo2", ...SOURCES.bbo2.start, show: "twins", pulse: "cw", compensate: 50, polariser: 45, rate: 2000 },
    "A pure single photon": { source: "tele", ...SOURCES.tele.start, show: "joint", pulse: "pulses", bandwidth: 0.6, profile: "gauss", filter: NONE },
    "Pure without filters, 2008": { source: "kdp2", ...SOURCES.kdp2.start, show: "joint", pulse: "pulses" },
  },
  buttons: [
    { label: "Match it", main: true, set: (p) => ({ ...p, ...matched(p) }) },
  ],
  clock: { unit: "pairs", step: 1, pace: (p) => p.rate, quick: { detail: "coarse" } },
  still: (p) => (p.show === "rings" ? 400 : 1200),
  simulate: (p, given) => new Spdc(p, { ...given, hue }),
  readings: ({ n, told, joint, twins }) => ({
    pairs: n, mismatch: told.lag, matching: told.share, signal: told.signal ?? null, idler: told.idler ?? null, angle: told.angle ?? null, width: told.width ?? null, walkOff: told.walkOff, delay: told.delay ?? null,
    rate: told.rate ?? null, purity: joint?.pure ?? null, overlap: twins?.alike ?? null, concurrence: twins?.alike ?? null,
  }),
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: null,
      label: "A laser runs through a crystal, whose optic axis or poled domains are drawn in it, and light of two colours comes out. Below, how well the crystal matches. Large, one of four pictures: the rings of light that a camera behind the crystal sees, the colours that come out as the crystal is tuned and at each angle, the colours of both photons of each pair, or the arrival times and coincidences of two polarisations.",
    }),
  },
  words: [
    STORY,
    "A photon of the laser becomes two. Their energies add up to its energy, and their momenta to its momentum, so one of the pair tells of the other. In glass or water that cannot be: blue light runs slower than red, and the sum never comes out. A crystal can treat two polarisations differently, or have its domains flipped every few micrometres, and make up for it.",
  ],
  tell: (frame, p) => {
    const { told, joint, twins, n } = frame;
    const row = [];
    if (told.matched) {
      row.push(["Signal and idler", `${nm(told.signal)} and ${nm(told.idler)}`]);
      row.push([told.angle ? "They leave at" : "They leave", told.angle ? `${told.angle.toFixed(2)}° to either side` : "straight ahead"]);
      row.push(["Width of their spectrum", told.width < 1 ? `${told.width.toFixed(2)} nm` : `${told.width.toFixed(1)} nm`]);
      if (typeOf(p) === "II") row.push(["The crystal pulls them apart by", time(abs(told.delay))]);
    }
    if (abs(told.walkOff) > 0.01) row.push(["The laser's energy walks off by", `${abs(told.walkOff).toFixed(2)}°`]);
    if (told.rate) {
      row.push(["Pairs into one beam", `${rates(told.rate)} a second${told.stays ? "" : ", too many: the beam does not stay this narrow"}`]);
      const each = told.each;
      row.push([pulsed(p) ? "Pairs in each pulse" : "Pairs in each nanosecond", `${each < 1e-3 ? each.toExponential(1).replace("e-", " · 10⁻").replace(/⁻(\d+)$/, (_, d) => `⁻${[...d].map((c) => "⁰¹²³⁴⁵⁶⁷⁸⁹"[c]).join("")}`) : each.toFixed(3)}${each > 0.1 ? ", so often two at once" : ""}`]);
    }
    if (twins) row.push(["Bell value $S$, at best", `${bellOf(twins.alike).toFixed(2)}, 2 without entanglement`]);
    const wavelengths = [p.pump, 2 * p.pump, ...(told.matched ? [told.signal, told.idler] : [])].map((v) => v / 1000);
    row.unshift(...crystalStatus(SOURCES[p.source].crystal, wavelengths, poled(p) ? p.temperature : null));
    row.push(["Pairs shown", count(n)]);
    return {
      story: tale(frame, p),
      figure: joint?.pure ? [percent(joint.pure), "is how pure one photon is when the other has been found"]
        : twins ? [percent(twins.alike), "of the entanglement is left between the two polarisations"]
          : [percent(told.share), `of the best, for pairs of equal colour straight ahead. They are out of step by $${signed(told.lag / PI, abs(told.lag) < 31 ? 2 : 0)}\\,\\pi$`],
      key: { rings: p.paint === "polarisation" && typeOf(p) === "II" ? `Colours: ${poles(p)[0]} and ${poles(p)[1]} polarisation.` : "Colours stand for wavelengths, as the bar says. Most of this light is infrared.", tuning: "Colours stand for wavelengths. Most of this light is infrared.",
        joint: "Here hue is the phase of the amplitude: one hue where it is positive, the other where it is negative.", twins: "Shaded: the two ways round. Dashed below: complete entanglement." }[p.show],
      rows: row,
    };
  },
  notes: [
    ["Keeping in step", "All through the crystal the laser makes a little light of two new colours. What is made early and what is made late only add up if the new waves travel in step with the laser's. How far they are out of step at the end is $\\Delta k\\cdot L$, and the brightness goes as $\\sin^2x/x^2$ of half of that. A longer crystal is brighter and pickier."],
    ["Turn it, heat it, flip it", "In BBO and KDP the laser has the polarisation whose speed depends on the angle to the optic axis, so turning the crystal sets it. In KTP and lithium niobate the sign of the crystal's response is flipped every few micrometres, just when the light has got out of step. Warmth then does the fine tuning."],
    ["Types", "In type 0 all three waves have the same polarisation. In type I the pair has the other one than the laser. In type II the two photons have one each."],
    ["The rings", "Each point adds up all colours that reach it, with plane waves for the laser. For type II the ring of the extraordinary light leans towards the optic axis, which here lies in the horizontal plane. In “Photon by photon” each dot is drawn from the same odds, and its partner a moment later on the other side, blurred by the spread of directions in the laser's beam."],
    ["The detectors", "For the joint spectrum and the polarisations two detectors stand where the pairs of equal colours go: on opposite sides, above and below the laser, if there is a ring, and otherwise straight ahead. The filter is centred on the two colours of that pair, in every picture."],
    ["Which came first", "In type II one photon is faster. A pair is born anywhere in the crystal, so the head start is anything from nothing to the whole length's worth. A second crystal of half the length, turned by 90°, moves the middle of that to 0, and then both stories look alike."],
    ["How many pairs", "For the poled crystals the number is worked out for a laser and a collected beam that stay as narrow as they are all through the crystal, from a published formula that agreed within 1% to a third with three measurements. For the rings of BBO no such number is given, nor for a strength that rises and falls."],
    ["What the model leaves out", "One pair at a time: the more power, the more often two pairs come at once, and at very high power the light is squeezed light and not pairs. The crystal has no losses and no reflections. Its response has the same strength in all directions shown. Focusing, and the walk-off that makes rings patchy in thick crystals, are left out of the pictures."],
    ["Where the numbers come from", "Refractive indices: BBO from Tamošauskas and others (2018), KDP from Zernike (1964), KTP from Kato and Takaoka (2002) with Emanueli and Arie (2003) for warmth, lithium niobate with 5% magnesium oxide from Gayer and others (2008). Other published formulas for the same crystals move a matching temperature by some 10 to 30 °C. So a real crystal is tuned until it works."],
  ],
});
