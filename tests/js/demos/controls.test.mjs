// Controls of single labs that do more than set one number: arms, rings and marks that a hand drags, undo that outlives a start once more, and settings that
// follow each other. Links from before keep what they showed.
//
//     node tests/js/demos/controls.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { asLink } from "../../../demos/kit/advanced.js";
import { defaults, settle } from "../../../demos/kit/define.js";
import { read } from "../../../demos/kit/given.js";
import { Run } from "../../../demos/kit/run.js";
import { stirap } from "../../../js/stirap.js";
import { Universe } from "../../../demos/universe.js";
import { Model } from "../../../demos/standard-model.js";
import { Perturbed, sketch } from "../../../demos/parts/perturbed.js";
import { FlightRun } from "../../../demos/fourier-flight.js";
import { layout as comb } from "../../../demos/number-states.js";
import { $, parse, run as pass, settle as lay } from "../page.mjs";
import { mount } from "../../../demos/index.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const open = async (name, more) => {
  parse('<body><section id="a"></section></body>');
  const view = mount($("a"), name, { seed: 1, play: false, worker: false, buttons: true, ...more });
  lay([$("a")]);
  await pass(3);
  const press = (text) => $("a").querySelectorAll("button").find((b) => b.textContent === text);
  return { view, canvas: view.main.canvas, press };
};
const mouse = (clientX, clientY) => ({ pointerId: 1, pointerType: "mouse", button: 0, clientX, clientY });
/** Drags from one point to another with a mouse. */
const drag = async (canvas, from, to) => {
  canvas.fire("pointerdown", mouse(...from));
  canvas.fire("pointermove", mouse((from[0] + to[0]) / 2, (from[1] + to[1]) / 2));
  canvas.fire("pointermove", mouse(...to));
  canvas.fire("pointerup", mouse(...to));
  await pass(3);
};
/** Every point of a picture that a hand can take hold of. */
const grips = ({ canvas, view }) => {
  const { hand } = view.demo.pictures.stage;
  const state = { ...view.shown, params: view.params, w: canvas.clientWidth, h: canvas.clientHeight, room: view.main.room, head: view.main.head, hands: true, keep: { ...view.main.keep } };
  const out = [];
  for (let y = 2; y < state.h; y += 4) for (let x = 2; x < state.w; x += 4) if (hand.down({ x, y }, { ...state, keep: { ...state.keep } }, view)) out.push([x, y]);
  return out;
};

test("bell: an arm is dragged round its detector, and nothing else there is held", async () => {
  const it = await open("bell");
  const { view, canvas } = it;
  const all = grips(it);
  assert.ok(all.length > 10 && all.every(([, y]) => y < 0.45 * canvas.clientHeight));
  const before = { ...view.params };
  const from = all.filter(([x]) => x < canvas.clientWidth / 2).reduce((a, b) => (b[1] < a[1] ? b : a)); // the arm a stands upright at the start
  const left = all.filter(([x]) => x < canvas.clientWidth / 2).map(([x]) => x);
  await drag(canvas, from, [Math.max(...left) + 60, from[1] + 24]);
  assert.ok(view.params.a > before.a + 30 && view.params.a <= 180 && view.params.a % 5 === 0, `${view.params.a}`);
  assert.deepEqual({ ...view.params, a: before.a }, before);
  await drag(canvas, grips(it).filter(([x]) => x > canvas.clientWidth / 2)[0], [canvas.clientWidth / 2, 0]);
  assert.ok([view.params.b, view.params.b2].includes(0), "on the far side an arm stays at its end");
  view.destroy();
});

test("path-integral: the detector goes up and down with the pointer", async () => {
  const it = await open("path-integral", { params: { sum: "one" } });
  const { view, canvas } = it;
  const all = grips(it);
  const [x, y] = [0, 1].map((k) => all.reduce((s, p) => s + p[k], 0) / all.length);
  assert.ok(all.length > 20 && all.every((p) => Math.hypot(p[0] - x, p[1] - y) < 20));
  const { detector } = view.params;
  await drag(canvas, [x, y], [x - 30, y + 20]);
  assert.ok(view.params.detector < detector - 0.2, `${view.params.detector}`);
  await drag(canvas, [x, y + 20], [x, y]);
  near(view.params.detector, detector, 0.051);
  await drag(canvas, [x, y], [x, -400]);
  assert.equal(view.params.detector, 3);
  view.destroy();
});

test("teleportation: the ring turns Alice's arrow in steps of 5°, and only with one qubit", async () => {
  const it = await open("teleportation");
  const { view, canvas } = it;
  const all = grips(it);
  const [x, y] = [0, 1].map((k) => all.reduce((s, p) => s + p[k], 0) / all.length);
  assert.ok(all.length > 20 && x < canvas.clientWidth);
  const { ball } = view.main.keep.starts[0];
  const to = [(x + ball.x) / 2, (y + ball.y) / 2]; // halfway to the middle, where the arrow points more towards the viewer or away
  await drag(canvas, [x, y], to);
  const { tilt, turn } = view.params;
  assert.ok((tilt !== 60 || turn !== 130) && tilt % 5 === 0 && turn % 5 === 0 && turn < 360, `${tilt}, ${turn}`);
  const [{ at }] = view.main.keep.starts;
  near(Math.hypot(at[0] - to[0], at[1] - to[1]), 0, 0.1 * ball.radius, "off the pointer by");
  view.set({ send: "cat" });
  await pass(3);
  assert.equal(grips(it).length, 0);
  view.destroy();
});

test("number-states: a press on the comb takes the questions over, and one above it does not", async () => {
  for (const ask of ["steady", "best"]) {
    const { view, canvas } = await open("number-states", { params: { ask } });
    const on = comb({ w: canvas.clientWidth, h: canvas.clientHeight, room: view.main.room, head: view.main.head }, view.params, true);
    const press = async (y) => {
      canvas.fire("pointerdown", mouse(on.x(3), y));
      canvas.fire("pointerup", mouse(on.x(3), y));
      await pass(3);
    };
    await press(on.bars.y + 5);
    assert.equal(view.params.ask, ask);
    await press(on.teeth.y + on.teeth.h / 2);
    assert.deepEqual([view.params.ask, view.params.shift], ["you", 3]);
    view.destroy();
  }
});

test("hong-ou-mandel: moving the delay holds it, and the link says so", async () => {
  const demo = find("hong-ou-mandel");
  assert.equal(demo.params.delay.off, undefined);
  const { view } = await open("hong-ou-mandel");
  assert.equal(view.params.scan, "sweep");
  view.set({ delay: 45 });
  await pass(3);
  assert.deepEqual([view.params.scan, view.params.delay, view.readings.delay > 0], ["hold", 45, true]);
  for (const params of [{ delay: 45 }, { delay: 45, scan: "sweep" }, { scan: "hold" }, {}]) {
    view.set({ ...defaults(demo), scan: "sweep", ...params });
    await pass(3);
    const { params: again } = read(demo, `?${asLink(view)}`).options;
    assert.deepEqual(settle(demo, again), { ...view.params }, JSON.stringify(params));
  }
  view.destroy();
});

test("shor: the base ends at N − 2, drawing one is a choice, and an old link has the base it had", () => {
  const demo = find("shor");
  assert.deepEqual(demo.params.a.limits({ modulus: 21 }), [2, 19]);
  assert.equal(settle(demo, { modulus: 15, draw: "one", a: 89 }).a, 13);
  for (const [search, draw, a] of [["?base=7&modulus=15", "one", 7], ["?base=2&modulus=91", "one", 2], ["?base=1", "each", 2], ["", "each", 2]]) {
    const { options: { params }, wrong } = read(demo, search);
    assert.deepEqual([settle(demo, params).draw, settle(demo, params).a, wrong], [draw, a, []], search);
  }
  assert.equal(new Run(demo, { base: 7 }, { seed: 1 }).readings.base, 8, "7 divides 21");
  assert.equal(demo.params.a.text(7, { modulus: 21 }), "8");
});

test("qubit-decoherence: no more qubits are in the state 1 than there are", () => {
  const demo = find("qubit-decoherence");
  assert.deepEqual(demo.params.ones.limits({ qubits: 6 }), [0, 6]);
  assert.equal(settle(demo, { qubits: 6, state: "dicke", ones: 30 }).ones, 6);
});

test("perturbation: a stroke can be taken back, and the drawing cleared, kept through the show and brought back after a start once more", () => {
  const run = new Perturbed(settle(find("perturbation"), { change: "drawn" }));
  const first = sketch();
  assert.deepEqual([run.frame().strokes, run.frame().blank], [0, false]);
  const stroke = (v) => {
    run.draw(0.2, v);
    run.draw(0.2, v, 0.8, v);
    run.settle();
  };
  stroke(1);
  const one = run.drawn.slice();
  stroke(-0.5);
  assert.equal(run.frame().strokes, 2, "one step for a stroke, however many moves it has");
  run.undo();
  assert.deepEqual(run.drawn, one);
  run.clear();
  const { blank, energy, errors, psi } = run.frame();
  assert.ok(blank && Math.abs(energy - 1) < 1e-9 && errors.every((v) => v < 1e-9) && psi.exact.every(Number.isFinite), "no change at all leaves the level where it was");
  run.undo();
  assert.deepEqual(run.drawn, one);
  // The strength goes up and down again, and never comes to rest at the end, where the show would start anew.
  let most = 0;
  for (let i = 0; i < 900; i++) {
    const { t } = run;
    run.advance(Math.min(1 / 300, 1 - t));
    assert.ok(run.t < 1 && run.t >= 0);
    most = Math.max(most, run.t);
  }
  assert.ok(most > 0.999 && run.t > 0.9);
  run.seek(1);
  assert.ok(run.t < 1);
  run.afresh();
  assert.deepEqual([run.t, run.drawn], [0, first]);
  run.undo();
  assert.deepEqual(run.drawn, one);
});
test("perturbation: a start once more is where a new run begins, also for a change that is not drawn", () => {
  for (const params of [{}, { system: "two" }, { change: "drawn" }]) {
    const own = settle(find("perturbation"), params);
    const [run, anew] = [new Perturbed(own), new Perturbed(own)];
    run.seek(0.6);
    assert.ok(run.frame().strength > 0);
    run.afresh();
    const [is, was] = [run.frame(), anew.frame()];
    assert.deepEqual([is.t, is.strength, is.energy, is.now], [0, 0, was.energy, was.now], JSON.stringify(params));
  }
});
test("perturbation: on the page its two buttons stand beside a drawing alone", async () => {
  const { view, press } = await open("perturbation");
  assert.ok(press("Undo").hidden && press("Clear the drawing").hidden);
  view.set({ change: "drawn" });
  await pass(3);
  assert.ok(!press("Undo").hidden && press("Undo").disabled && !press("Clear the drawing").disabled);
  press("Clear the drawing").click();
  await pass(3);
  assert.ok(!press("Undo").disabled && press("Clear the drawing").disabled);
  view.destroy();
});

test("perturbation: on the page a drawing outlives the end of the show, and so does one that Start again has put into the undo", async () => {
  const { view, press } = await open("perturbation", { params: { change: "drawn" }, play: true, speed: 10 });
  const mean = () => view.shown.frame.shape.reduce((s, v) => s + v, 0) / view.shown.frame.shape.length;
  const rounds = async () => { // twice the run and its rest, at a sixtieth of a second a frame
    let most = 0;
    for (let i = 0; i < 400; i++) {
      await pass(1);
      most = Math.max(most, view.t);
    }
    assert.ok(most > 0.99, `${most}`);
  };
  view.act("draw", 0, 1, 1, 1);
  view.act("settle");
  await rounds();
  near(mean(), 1, 1e-9);
  press("Start again").click();
  await rounds();
  assert.ok(mean() < 0.5 && view.playing);
  press("Undo").click();
  await pass(3);
  near(mean(), 1, 1e-9);
  view.destroy();
});

test("fourier-flight: the preset once more and another preset both go into the undo", () => {
  const run = new FlightRun({ ...defaults(find("fourier-flight")), scene: "gaussian" });
  run.mark();
  run.paint("momentum", "amp", [3, 3], [5, 3], 1, 0);
  const painted = run.initial.re.slice();
  run.reload();
  assert.notDeepEqual(run.initial.re, painted);
  run.undo();
  assert.deepEqual(run.initial.re, painted);
  assert.ok(run.set({ ...run.params, scene: "vortex" }, ["scene"]));
  run.undo();
  assert.deepEqual(run.initial.re, painted);
  assert.equal(run.frame().undo, 1, "and the stroke before it");
});

test("universe: one built by hand comes back after Start again, and after another one to start from", () => {
  const demo = find("universe");
  const params = settle(demo, {});
  const it = new Universe(params);
  it.advance(1);
  assert.equal(it.set({ ...params, universe: "four" }, ["universe"]), false, "with nothing built there is nothing to keep");
  const id = Object.keys(it.full.fermions)[0];
  it.drop(id);
  const built = it.full;
  assert.ok(!built.fermions[id]);
  it.afresh();
  assert.ok(it.full.fermions[id] && it.t === 0 && !it.touched && it.frame().undone);
  assert.ok(it.frame().coming, "it shows itself as at first");
  it.undo();
  assert.equal(it.full, built);
  assert.ok(it.touched);
  assert.ok(it.set({ ...params, universe: "four" }, ["universe"]));
  assert.notEqual(it.full, built);
  it.undo();
  assert.equal(it.full, built);
  it.undo();
  assert.ok(it.full.fermions[id] && !it.frame().undone, "and the step that led to it");
});
test("universe: a start once more has the sky that its seed gives", () => {
  const demo = find("universe");
  const run = new Run(demo, { show: "clumping" }, { seed: 5 });
  const film = () => (run.advance(3), JSON.stringify(run.frame.clumps));
  const first = film();
  run.act("sky");
  run.act("afresh");
  assert.equal(film(), first);
});

test("standard-model: a board outlives Restart in the undo, and another process or level and back", () => {
  const demo = find("standard-model");
  for (const [params, other] of [[{}, { goal: "free" }], [{ view: "levels" }, { view: "sandbox" }]]) {
    const own = settle(demo, params);
    const it = new Model(own);
    const kind = it.frame().parts?.[0] ?? "ffA";
    it.put(kind, 200, 150);
    it.put(kind, 320, 220);
    const board = it.frame().board;
    assert.equal(board.vertices.length, 2, JSON.stringify(params));
    it.advance(1);
    it.restart();
    assert.ok(it.t === 0 && it.frame().back && !(it.mine && it.board.vertices.length));
    it.back();
    assert.deepEqual(it.frame().board, board);
    assert.ok(it.mine && it.frame().back, "and the steps before it");
    const away = settle(demo, { ...own, ...other });
    it.set(away, Object.keys(other));
    assert.equal(it.board.vertices.length, 0);
    it.set(own, Object.keys(other));
    assert.deepEqual(it.frame().board, board);
    it.back();
    assert.equal(it.board.vertices.length, 1);
  }
});
test("standard-model: on a tall board the same lines come in and go out after Restart and back, and after another process and back", () => {
  const demo = find("standard-model");
  const own = settle(demo, { view: "sandbox", goal: "free" });
  const it = new Model(own);
  const size = [300, 500];
  it.put("ffA", 0.1, 0.5, size);
  it.put("ffA", 0.4, 0.1, size);
  it.cut(0);
  it.join(["v1", 1], ["v2", 0]);
  const { ins, outs } = it.frame().is;
  assert.deepEqual([ins.length, outs.length], [2, 2]);
  const same = (how) => assert.deepEqual([it.frame().is.ins, it.frame().is.outs], [ins, outs], how);
  it.restart();
  it.back();
  same("Restart");
  it.set(settle(demo, { view: "sandbox", goal: "glue" }), ["goal"]);
  it.set(own, ["goal"]);
  same("another process");
});
test("standard-model: what has been found is there again too", () => {
  const demo = find("standard-model");
  const own = settle(demo, {});
  const it = new Model(own);
  Object.assign(it, { mine: true, found: [0], done: null });
  it.set(settle(demo, { goal: "glue" }), ["goal"]);
  assert.deepEqual(it.found, []);
  it.set(own, ["goal"]);
  assert.deepEqual([it.found, it.mine], [[0], true]);
  it.restart();
  assert.deepEqual(it.found, []);
  it.back();
  assert.deepEqual(it.found, [0]);
});

test("stirap-courier: Reset contract puts the pulses back, and the order of the pulses reads in words", async () => {
  const demo = find("stirap-courier");
  const { text } = demo.params.delay;
  assert.deepEqual([-0.18, 0, 0.05].map((v) => text(v)), ["Pump 18% ahead", "both together", "Stokes 5% ahead"]);
  for (const delay of [-0.18, 0.18]) { // and the one that it names does come first
    const { points } = stirap.evolve({ duration: 90, amplitude: 1, delay, width: 0.12, samples: 900 });
    const [pump, stokes] = ["pump", "stokes"].map((name) => points.reduce((a, b) => (b[name] > a[name] ? b : a)).t);
    near(Math.abs(pump - stokes) / 90, 0.18, 0.01);
    assert.ok(text(delay).startsWith(pump < stokes ? "Pump" : "Stokes"));
  }
  const { view, press } = await open("stirap-courier", { params: { mission: 1, duration: 40, delay: 0.2 } });
  press("Reset contract").click();
  await pass(3);
  const { mission, duration, amplitude, delay, width } = view.params;
  assert.deepEqual([mission, duration, amplitude, delay, width], [1, 75, 1, -0.18, 0.12]);
  view.destroy();
});

test("sculptor: a slider shows its own amount, and the shares add up beside the picture", () => {
  const demo = find("sculptor");
  const params = settle(demo, demo.presets.Fountain);
  assert.deepEqual([demo.params.p0.text(70, params), demo.params.p0.text(-25, params), demo.params.p0.text(0, params)], ["70", "25, turned over", "none"]);
  const shares = demo.tell(new Run(demo, params).frame).rows.find(([words]) => words === "Share of each state")[1];
  assert.equal(shares, "2p₀ 33%, 3d₀ 33%, 4f₀ 33%");
});

test("hydrogen: the presets do what they are called", () => {
  const demo = find("hydrogen");
  const made = Object.entries(demo.presets).map(([name, params]) => [name.split(":")[0], new Run(demo, params)]);
  const of = (name) => made.find(([it]) => it === name)[1];
  assert.equal(of("The ground state").readings.period, null);
  const means = (run) => [0, 0.25, 0.5].map((t) => (run.seek(t), run.frame.mean));
  const [up, , down] = means(of("Swings and shines"));
  near(up[2], 0.745, 1e-3); // ⟨1s|z|2p₀⟩ = 2⁷√2/3⁵ a₀
  near(up[2], -down[2], 1e-9);
  const round = means(of("Goes round"));
  near(Math.hypot(...round[0]), Math.hypot(...round[1]), 1e-9);
  near(round[0][0] * round[1][0] + round[0][1] * round[1][1], 0, 1e-9);
  assert.ok(means(of("Breathes and stays dark")).flat().every((v) => Math.abs(v) < 1e-9));
  near(Math.abs(of("Lopsided and still").readings.z), 3, 1e-6); // ⟨2s|z|2p₀⟩ = 3 a₀
});

test("the examples in the notes of the settings are what the labs give", () => {
  const at = (name, params, t) => {
    const run = new Run(find(name), params, { seed: 1 });
    run.seek(t ?? run.end);
    return run;
  };
  // ion-gate: four loops take twice as long as one, half as wide, and 1 kHz costs 5%.
  const [one, four] = [1, 4].map((loops) => at("ion-gate", { loops }));
  near(one.t, 100, 1e-6);
  near(four.t, 200, 1e-6);
  near(four.frame.radius, one.frame.radius / 2, 1e-9);
  near(at("ion-gate", { off: 1 }).readings.last, 0.95, 0.005);
  // eraser
  near(at("eraser", { coherence: 50, rate: 5000 }, 20000).readings.sorted, 0.5, 0.03);
  const none = at("eraser", { coherence: 0, turn: 0 }, 10).readings;
  near(none.distinguishability, 1, 1e-9);
  // ghost
  near(at("ghost", {}, 10).readings.blur, 0.12, 0.002);
  near(at("ghost", { source: "thermal" }, 10).readings.genuine, 0.01, 0.002);
  assert.equal(at("ghost", { source: "classical", plane: "momentum" }, 10).readings.blur, null);
  // squeezing, in decibels below the limit
  for (const [way, least] of [["twist", 9], ["twoaxis", 11], ["turn", 8], ["measure", 12]]) {
    const { still } = find("squeezing");
    near(-10 * Math.log10(at("squeezing", { way }, still(settle(find("squeezing"), { way }))).readings.wineland), least, 0.6, way);
  }
  // cat: rates of n(n − 1)κ₂ and n(n − 1)(n − 2)κ₃ for 5 quanta, and what each does to the parity
  const fock = (more, t) => at("cat", { state: "fock", quanta: 5, ...more }, t).readings;
  const small = 0.01;
  near((5 - fock({ decay: "two", pairs: 0.01 }, small).quanta) / (2 * small), 1 / 5, 0.002);
  near((5 - fock({ decay: "three", triples: 0.002 }, small).quanta) / (3 * small), 1 / 8, 0.006);
  near(at("cat", { decay: "two" }, 3).readings.parity, 1, 1e-6);
  assert.ok(at("cat", { decay: "three" }, 3).readings.parity < 0.5);
  // topological-conveyor: an offset of 1 with Δ at 0.45
  const missed = at("topological-conveyor", { contrast: 0.25, stagger: 0.45, bias: 1, duration: 18 }).readings;
  assert.ok(missed.index === 0 && Math.abs(missed.carried) < 0.1, `${missed.carried}`);
});
