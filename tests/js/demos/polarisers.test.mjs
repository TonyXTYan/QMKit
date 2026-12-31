// Three polarisers: the light against its field, worked out another way, the photons against their chances, what the page says, and what a hand does.
//
//     node tests/js/demos/polarisers.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle as watch } from "../page.mjs";
import { mount, run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { Recorder, themes } from "../../../demos/kit/draw.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { plain } from "../../../demos/kit/tex.js";
import demo, { look, rowOf } from "../../../demos/polarisers.js";
import { Photons, chance, degree, field, filter, ladder, light, plate, share, split, stages, through } from "../../../demos/parts/polarisers.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const alike = (a, b, tolerance = 1e-12, words = "") => a.forEach((v, k) => near(v, b[k], tolerance, `${words} [${k}]`));
const rad = (v) => (v * Math.PI) / 180;

// --- the field by 2 × 2 matrices of [re, im], and the four numbers measured as a laboratory would: with six filters ---------------------------------------------
const mul = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c];
const add = (p, q) => [p[0] + q[0], p[1] + q[1]];
const by = (m, v) => m.map((row) => row.map((z, k) => mul(z, v[k])).reduce(add));
/** u u† times a number, for a unit vector u. */
const onto = (u, z) => u.map((p) => u.map((q) => mul(z, mul(p, [q[0], -q[1]]))));
const both = (m, n) => m.map((row, i) => row.map((z, j) => add(z, n[i][j])));
const across = (angle) => [[Math.cos(rad(angle)), 0], [Math.sin(rad(angle)), 0]];
const matrix = ({ angle, passes = 1, leaks = 0, delay }) => (delay === undefined
  ? both(onto(across(angle), [Math.sqrt(passes), 0]), onto(across(angle + 90), [Math.sqrt(leaks), 0]))
  : both(onto(across(angle), [1, 0]), onto(across(angle + 90), [Math.cos(rad(delay)), Math.sin(rad(delay))])));
const power = (v) => v.reduce((s, [a, b]) => s + a * a + b * b, 0);
const seen = (u, v) => power(by(onto(u, [1, 0]), v));
const h = Math.SQRT1_2;
const measured = (v) => [power(v), seen(across(0), v) - seen(across(90), v), seen(across(45), v) - seen(across(135), v), seen([[h, 0], [0, h]], v) - seen([[h, 0], [0, -h]], v)];
const mean = (list) => list[0].map((_, k) => list.reduce((s, v) => s + v[k], 0) / list.length);

const random = randomFrom(7);
const anyPiece = () => (random() < 0.5 ? { angle: 180 * random(), passes: random(), leaks: random() } : { angle: 180 * random(), delay: 360 * random() });

test("filters and plates do to the four numbers what they do to the field, also to a mixture of fields", () => {
  for (let k = 0; k < 200; k++) {
    let fields = Array.from({ length: 1 + (k % 3) }, () => [0, 1].map(() => [random() - 0.5, random() - 0.5]));
    let s = mean(fields.map(measured));
    for (let i = 0; i < 5; i++) {
      const piece = anyPiece();
      fields = fields.map((v) => by(matrix(piece), v));
      s = piece.delay === undefined ? filter(s, piece) : plate(s, piece);
      alike(s, mean(fields.map(measured)), 1e-12, `piece ${i}`);
    }
  }
});

test("the field that is drawn has the numbers of its light, and goes on from one piece to the next", () => {
  for (let k = 0; k < 100; k++) {
    const v = [0, 1].map(() => [random() - 0.5, random() - 0.5]);
    const s = measured(v);
    alike(measured(field(s)), s, 1e-12);
    const piece = anyPiece();
    const out = through(v, piece);
    alike(out.flat(), by(matrix(piece), v).flat(), 1e-12, "through");
    const next = piece.delay === undefined ? filter(s, piece) : plate(s, piece);
    alike(field(next, v, piece).flat(), out.flat(), 1e-9, "its phase goes on");
  }
  assert.deepEqual(field(light("plain")).flat().map(Math.abs), [0, 0, 0, 0]);
});

test("none, an eighth, a quarter and nearly a half: the rows that everybody asks about", () => {
  const plain = light("plain");
  near(share(plain, [{ angle: 0 }, { angle: 90 }]), 0, 1e-16);
  near(share(plain, [{ angle: 0 }, { angle: 45 }, { angle: 90 }]), 1 / 8, 1e-15);
  for (let a = 0; a <= 180; a += 7.5) {
    near(share(plain, [{ angle: 0 }, { angle: a }, { angle: 90 }]), Math.sin(rad(2 * a)) ** 2 / 8, 1e-15);
    near(share(light("linear", 20), [{ angle: a }]), Math.cos(rad(a - 20)) ** 2, 1e-15);
    near(share(plain, [{ angle: 0 }, { angle: 45, delay: 90 }, { angle: a }]), 1 / 4, 1e-15, "light that goes round");
  }
  for (const n of [0, 1, 5, 20, 400]) {
    const now = share(plain, ladder(n));
    near(now, 0.5 * Math.cos(Math.PI / (2 * (n + 1))) ** (2 * (n + 1)), 1e-14);
    assert.ok(now >= 0.5 * (1 - Math.PI ** 2 / (4 * (n + 1))) - 1e-15 && now < 0.5);
  }
  near(share(plain, [{ angle: 0 }, { angle: 45, delay: 180 }, { angle: 90 }]), 1 / 2, 1e-15);
});

test("a half-wave plate mirrors, a quarter-wave plate makes light go round, and the arrow says which way", () => {
  for (const [phi, theta] of [[0, 45], [20, 50], [130, 10]]) {
    alike(plate(light("linear", phi), { angle: theta, delay: 180 }), light("linear", 2 * theta - phi), 1e-14);
    alike(plate(light("linear", phi), { angle: phi + 45, delay: 90 }), light("right"), 1e-14);
    alike(plate(light("linear", phi), { angle: phi - 45, delay: 90 }), light("left"), 1e-14);
    const s = [1, 0.3, -0.5, 0.6];
    alike(plate(plate(s, { angle: theta, delay: 70 }), { angle: theta + 90, delay: 70 }), s, 1e-14);
  }
  // Re(J exp(i(kx − ωt))) at one place: from the horizontal to the vertical as time goes on, which is anticlockwise for someone who faces the light.
  const J = field(light("left"));
  const at = (wt) => J.map(([re, im]) => re * Math.cos(-wt) - im * Math.sin(-wt));
  alike(at(0), [h, 0], 1e-15);
  alike(at(Math.PI / 2), [0, h], 1e-15);
});

test("a real filter leaks and leaves the light partly polarised, and nothing gets more than it had", () => {
  const s = filter(light("plain"), { angle: 0, passes: 0.8, leaks: 0.02 });
  alike([s[0], degree(s)], [0.41, 0.78 / 0.82], 1e-15);
  near(share(light("plain"), [{ angle: 0, passes: 0.8, leaks: 0.02 }, { angle: 90, passes: 0.8, leaks: 0.02 }]), 0.016, 1e-15);
  for (let k = 0; k < 300; k++) {
    const pieces = Array.from({ length: 5 }, anyPiece);
    const all = stages(light("plain"), pieces);
    all.forEach((it, i) => {
      assert.ok(it[0] >= 0 && Math.hypot(...it.slice(1)) <= it[0] * (1 + 1e-12));
      if (i) assert.ok(it[0] <= all[i - 1][0] * (1 + 1e-12));
    });
    near(pieces.reduce((p, piece, i) => p * chance(all[i], piece), 1), all.at(-1)[0], 1e-12, "the chances one after the other");
  }
  assert.throws(() => light("elliptic"), /plain, linear, left or right/);
});

test("photons stop where their chances say, and their count settles on the share", () => {
  for (const pieces of [[{ angle: 0 }, { angle: 45 }, { angle: 90 }], [{ angle: 10 }, { angle: 60, delay: 90 }, { angle: 100, passes: 0.8, leaks: 0.05 }], ladder(12)]) {
    const it = new Photons(light("plain"), pieces, { random: randomFrom(3) });
    const n = 200000;
    for (let i = 0; i < n; i++) it.count(it.send());
    const all = stages(light("plain"), pieces);
    it.passed.forEach((got, k) => near(got / n, all[k + 1][0], 4.5 * Math.sqrt((all[k + 1][0] * (1 - all[k + 1][0])) / n) + 1e-12, `piece ${k}`));
    assert.equal(it.through, it.passed.at(-1));
  }
  const dark = new Photons(light("plain"), [{ angle: 0 }, { angle: 90 }], { random: randomFrom(1) });
  for (let i = 0; i < 20000; i++) dark.count(dark.send());
  assert.equal(dark.through, 0);
});

test("the lab counts a photon once it has arrived, goes on at another rate, and gives the same for a seed", () => {
  const set = { light: "photons", rate: 100 };
  const a = run("polarisers", set, { seed: 5 });
  a.seek(1);
  assert.equal(a.frame.n, 0, "the first are still on their way");
  a.seek(41.1);
  assert.equal(a.frame.n, 4008, "all that were sent more than a flight ago");
  near(a.frame.measured, 1 / 8, 5 * a.frame.error);
  const b = run("polarisers", set, { seed: 5 });
  for (let i = 0; i < 411; i++) b.advance(0.1);
  assert.deepEqual([b.frame.n, b.frame.passed], [a.frame.n, a.frame.passed]);
  a.set({ rate: 4000 });
  a.advance(1);
  assert.ok(a.frame.n >= 4100 && a.frame.passed[0] >= b.frame.passed[0], "a new rate keeps the count");
  a.set({ angle2: 30 });
  assert.equal(a.frame.n, 0, "a new angle starts another");
  assert.equal(run("polarisers", { light: "wave" }).readings.n, undefined);
});

test("a higher rate looks it: the photons fly faster and closer together, and a change of rate loses none", () => {
  const rates = demo.params.rate.options.map(([v]) => +v);
  const looks = rates.map((rate) => ({ rate, ...look(rate) }));
  looks.slice(1).forEach((it, i) => {
    assert.ok(it.flight <= looks[i].flight, `${it.rate} is no slower`);
    assert.ok(it.rate * it.flight / it.every > looks[i].rate * looks[i].flight / looks[i].every * 0.95, `${it.rate}: at least as many in the row`);
    assert.ok(it.rate / it.every > looks[i].rate / looks[i].every * 1.5, `${it.rate}: more are drawn each second`);
  });
  const it = run("polarisers", { light: "photons", rate: rates[0] }, { seed: 3 });
  let sent = 0;
  for (const rate of [...rates, ...rates.slice().reverse()]) {
    it.set({ rate });
    for (let i = 0; i < 50; i++) it.advance(0.1);
    sent += Math.floor(5 * rate + 1e-6);
    assert.ok(it.frame.latest.length < 100);
  }
  it.set({ rate: rates[0] });
  for (let i = 0; i < 24; i++) it.advance(0.1);
  near(it.frame.n, sent, 2);
});

test("a beam splitter sorts the light by its field and loses none, and every photon that comes to it clicks in one of the two buckets", () => {
  for (let i = 0; i < 100; i++) {
    const v = [[random() - 0.5, random() - 0.5], [random() - 0.5, random() - 0.5]];
    const angle = 180 * random();
    const ways = split(measured(v), angle);
    ways.forEach((s, way) => alike(s, measured(by(onto(across(angle + 90 * way), [1, 0]), v))));
    near(ways[0][0] + ways[1][0], power(v), 1e-12);
  }
  const row = { light: "photons", detector: "two", rate: 4000, piece2: "half", angle2: 15, piece3: "none", split: 90 }; // light at 30°
  const it = run("polarisers", row, { seed: 4 });
  it.seek(20);
  const { seen, both, through, n } = it.frame;
  near(both[0][0], 1 / 8, 1e-12);
  near(both[1][0], 3 / 8, 1e-12);
  assert.equal(seen[0].count + seen[1].count, through);
  seen.forEach((it) => near(it.count / n, it.share, 5 * it.error));
  assert.equal(it.frame.latest.filter(({ stop, way }) => stop !== null && way).length, 0);
  const sure = run("polarisers", { ...row, angle2: 45 }, { seed: 4 });
  sure.seek(20);
  assert.equal(sure.frame.seen[1].count, 0, "light along the splitter's own angle all goes ahead");
  // One bucket gives the same photons as before the splitter was there to be chosen.
  const bucket = run("polarisers", { ...row, detector: "one" }, { seed: 4 });
  bucket.seek(20);
  assert.equal(bucket.frame.seen.length, 1);
  assert.equal(bucket.frame.seen[0].count, bucket.frame.through);
  const { curve } = run("polarisers", { ...row, swept: 6 }).frame;
  assert.deepEqual([curve.i, curve.at], [6, 90]);
  for (const [angle, ahead, aside] of curve.points) near(ahead + aside, 1 / 2, 1e-12, angle);
});

test("the numbers keep their places while a hand turns a piece", () => {
  const lines = (light, angle2, t, detector = "one") => {
    const it = run("polarisers", { light, angle2, detector, split: angle2 }, { seed: 1 });
    it.seek(t);
    const { rows, figure } = demo.tell(it.frame, it.params);
    return [figure[1], ...rows.map(([name]) => name)];
  };
  for (const light of ["wave", "photons"]) for (const angle of [0, 2.5, 90, 177.5]) for (const t of [0, 40]) for (const end of ["one", "two"]) assert.deepEqual(lines(light, angle, t, end), lines(light, 45, 40, end));
});

test("the chart has room for what was counted, also when the first few photons are far from the curve", () => {
  const it = run("polarisers", { light: "photons" }, { seed: 15 });
  it.seek(7.42);
  assert.deepEqual([it.frame.n, it.frame.through], [10, 4]);
  const c = new Recorder("x-");
  demo.pictures.chart.still(c, { frame: it.frame, params: it.params, t: it.t, w: 320, h: 120, theme: themes.dark, keep: {}, ratio: 1 });
  const [, low, high] = c.svg(320, 120, { title: "", paper: "#000" }).match(/M[\d.]+ ([\d.]+)L[\d.]+ ([\d.]+)" fill="none" stroke="#ffffff" stroke-width="2"/).map(Number);
  assert.ok(high > 8 && low < 86, "the bar is inside");
  near((low - high) / 78 * 0.75, 2 * it.frame.error, 1e-3, "and whole");
});

test("what it says follows the row", () => {
  const told = (params, t = 30) => {
    const it = run("polarisers", params, { seed: 1 });
    it.seek(t);
    return demo.tell(it.frame, it.params);
  };
  const start = told({});
  assert.deepEqual(start.figure, ["12.5%", "of the light gets through"]);
  assert.match(plain(start.story), /1\/8 of the power/);
  assert.deepEqual(start.rows, [["After filter 1", "50.0%"], ["After filter 2", "25.0%"], ["After filter 3", "12.5%"]]);
  assert.match(told({ light: "photons" }).story, /yes-or-no question.*each of them whole/);
  assert.match(told({ piece2: "none" }).story, /put a third filter between/);
  assert.equal(told({ piece2: "none" }).figure[0], "0.0%");
  assert.equal(told(demo.presets["A half-wave plate instead"]).figure[0], "50.0%");
  assert.equal(told(demo.presets["Light that goes round"]).figure[0], "25.0%");
  assert.equal(told(demo.presets["Round, and back again"]).figure[0], "0.0%");
  assert.match(told({ row: "steps", steps: 20 }).figure[0], /^4[45]/);
  assert.match(told({ piece1: "none", piece2: "none", piece3: "none" }).story, /all the light arrives/);
  const many = { row: "steps", steps: 8 };
  assert.match(told(many).story, /the less is lost.*half of the light/);
  assert.match(told({ ...many, light: "photons" }).story, /each after the first with the chance \$\\cos\^2\$/);
  assert.match(told({ ...many, source: "linear", aim: 0 }).story, /nothing is lost after the first one/);
  assert.match(told({ ...many, source: "linear", aim: 90 }).story, /stops all of it/);
  assert.match(told({ row: "steps", steps: 0 }).story, /The last one stands across that.*put a third filter between/);
  assert.match(told({ ...many, passes: 80 }).story, /takes 20% .*lose more, not less/);
  assert.ok(parseFloat(told({ ...many, passes: 80, steps: 20 }).figure[0]) < parseFloat(told({ ...many, passes: 80 }).figure[0]));
  assert.match(told({ piece3: "none", leaks: 1 }).story, /not perfect/);
  for (const name of Object.keys(demo.presets)) for (const beam of ["wave", "photons"]) for (const words of [told({ ...demo.presets[name], light: beam }).story]) assert.ok(words.length > 40, name);
  assert.deepEqual(rowOf({ ...defaults(demo), piece1: "none" }).map(({ i }) => i), [2, 3]);
});

test("a bright beam is silent, and every photon that arrives clicks alike", () => {
  const it = run("polarisers", { light: "photons" }, { seed: 2 });
  const notes = [];
  let was = { frame: it.frame, params: it.params, t: it.t };
  for (let i = 0; i < 600; i++) {
    it.advance(0.1);
    const now = { frame: it.frame, params: it.params, t: it.t };
    notes.push(...demo.sound.hear(now, was));
    was = now;
  }
  assert.ok(Math.abs(notes.length - it.frame.through) <= 1 && notes.length > 5, `${notes.length} clicks for ${it.frame.through} photons`);
  assert.equal(new Set(notes.map(({ loud, pitch }) => `${loud} ${pitch}`)).size, 1);
  assert.deepEqual(demo.sound.hear({ frame: it.frame, params: { ...it.params, light: "wave" }, t: it.t }, was), []);
});

test("a hand turns a piece, changes it by its name, fills an empty place and turns the ball, and keys do it too", async () => {
  parse('<!DOCTYPE html><div id="a"></div>');
  const view = mount($("a"), "polarisers", { seed: 1, play: false, buttons: true, units: 900 });
  watch([$("a")]);
  await pass(3);
  const { canvas } = view.main;
  const spot = ([x, y]) => ({ clientX: x / 3, clientY: y / 3, pointerId: 1, pointerType: "mouse", button: 0 });
  const scene = () => view.main.keep.scene;
  const on = (i, angle, r) => {
    const { eye, middle, spots } = scene();
    return eye.put([spots.find((it) => it.i === i).x - middle, r * Math.cos(rad(angle)), r * Math.sin(rad(angle))]);
  };
  const drag = async (...way) => {
    canvas.fire("pointerdown", spot(way[0]));
    for (const at of way.slice(1)) canvas.fire("pointermove", spot(at));
    canvas.fire("pointerup", spot(way.at(-1)));
    await view.settled();
  };
  await drag(on(3, 80, 0.8), on(3, 95, 0.8), on(3, 110, 0.8), on(3, 130, 0.8));
  assert.deepEqual([view.params.angle3, view.params.swept, view.params.angle2], [140, 3, 45]);
  await drag(on(1, 0, 0.8), on(1, -20, 0.8));
  assert.equal(view.params.angle1, 160, "below the horizontal it goes on from 180°");
  const [x, y, w, tall] = scene().chips.find(({ i }) => i === 2).box;
  await drag([x + w / 2, y + tall / 2]);
  assert.equal(view.params.piece2, "half");
  assert.equal(view.params.piece4, "none");
  await drag(on(4, 0, 0));
  assert.equal(view.params.piece4, "filter");
  const { centre } = scene().ball;
  const yaw = view.main.table.yaw;
  await drag(centre, [centre[0] + 40, centre[1]]);
  assert.equal(view.main.table.yaw, yaw);
  assert.ok(view.main.keep.ball.yaw < 2.2);
  const key = async (name) => {
    canvas.fire("keydown", { key: name });
    canvas.fire("keyup", { key: name });
    await view.settled();
  };
  await key("5");
  await key("Enter");
  await key("ArrowLeft");
  assert.deepEqual([view.params.piece5, view.params.angle5], ["filter", 2.5]);
  await key("Escape");
  await key("ArrowLeft");
  assert.equal(view.params.angle5, 2.5, "without a piece in hand the keys turn the view");
  const press = (text) => $("a").querySelectorAll("button").find((b) => b.textContent === text && !b.hidden).fire("click");
  press("Take the second out");
  await view.settled();
  assert.equal(view.params.piece2, "none");
  press("Put a filter between");
  await view.settled();
  assert.deepEqual([view.params.piece2, view.params.angle2], ["filter", 45]);
  const named = async (i) => {
    const [x, y, w, tall] = scene().chips.find((it) => it.i === i).box;
    await drag([x + w / 2, y + tall / 2]);
  };
  await named(6);
  assert.equal(view.params.detector, "two", "a press on the detector's name puts the beam splitter there");
  await drag(on(6, 90, 0.7), on(6, 110, 0.7), on(6, 130, 0.7));
  assert.deepEqual([view.params.split, view.params.swept], [130, 6]);
  await key("6");
  await key("ArrowRight");
  assert.equal(view.params.split, 127.5);
  await key("Escape");
  await named(6);
  assert.equal(view.params.detector, "one");
  view.destroy();
});
