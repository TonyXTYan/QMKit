// Build a laser: the physics against published lasers and finer arithmetic, and what a hand does on the bench.
//
//     node tests/js/demos/laser.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import { Bench, advice, inUnits, partsOf } from "../../../demos/laser.js";
import { mount, run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { still } from "../../../demos/kit/still.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { CHANCE, FIELD, Lasing, eased } from "../../../demos/parts/lasing.js";
import * as L from "../../../demos/parts/laser.js";
import { TRAY, fits, hand, layout, putting, stand, used } from "../../../demos/parts/laser-view.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const { demo } = run("laser");
const own = defaults(demo);
const set = (name, more = {}) => ({ ...own, ...demo.presets[name], ...more });
const unit = (name, more) => inUnits(set(name, more));
const [ECDL, CHIP, BARE] = ["ECDL with a grating", "Gain chip and grating, at 1083 nm", "Plain laser diode"];

// --- against lasers that were built -------------------------------------------------------------------------------------------------------------
test("the grating laser at 780 nm tunes as that of Saliba and others", () => {
  const it = L.laser(unit(ECDL));
  near(it.moves.length / 1e15, -25, 3, "MHz for a nm");
  near(L.hopFree(unit(ECDL)) / 1e9, 8, 2, "GHz without a jump");
  assert.ok(L.hopFree(unit(ECDL), { track: 1 }) > 2 * L.hopFree(unit(ECDL)), "a grating that turns along goes further");
  assert.ok(L.hopFree(unit(ECDL, { gain: "coated" }), { track: 1 }) > 4 * L.hopFree(unit(ECDL), { track: 1 }), "and further still with a coated chip");
});
test("the gain chip has the threshold and the tuning that Shin and others measured", () => {
  const it = L.laser(unit(CHIP, { tune: 1080 }));
  near(1000 * it.threshold, 50, 2);
  near(it.moves.current / 1e9, -67, 4);
  near(it.moves.temp / 1e9, -5.4, 0.3);
  near(it.power / (0.195 - it.threshold), 0.57 / 0.83, 0.1, "W/A before their fibre");
  const reaches = (nm) => Math.abs(L.laser(unit(CHIP, { tune: nm })).lambda * 1e9 - nm) < 0.5;
  assert.deepEqual([1010, 1040, 1080, 1120, 1145].map(reaches), [false, true, true, true, false]);
});
test("diodes without anything outside", () => {
  const bare = L.laser(unit(BARE));
  assert.ok(bare.threshold > 0.03 && bare.threshold < 0.035);
  near(bare.moves.temp / 1e9, -30, 0.5);
  near(bare.moves.current / 1e12, -3, 0.1);
  near(bare.power / (0.08 - bare.threshold), 1.05, 0.1);
  const dfb = L.laser(unit("DFB diode"));
  near(dfb.moves.temp / 1e9, -25, 0.5);
  near(dfb.moves.current / 1e12, -1.2, 0.05);
});
test("the tapered chip gives what Voigt and others got", () => {
  near(L.tapered(2e-3, 1.2, 780).power, 0.28, 0.003);
  near(L.tapered(4e-3, 1.2, 780).power, 0.32, 0.003);
  assert.equal(L.tapered(0, 1.2, 780).power, 0);
  assert.equal(L.tapered(4e-3, 1.2, 1083).power, 0);
});

// --- against finer arithmetic -------------------------------------------------------------------------------------------------------------------
test("the search for modes misses none that a search ten times as fine finds, and picks the one that needs least", () => {
  for (const p of [unit(ECDL), unit(ECDL, { piezo: 0.123, current: 55 }), unit(CHIP), unit("ECDL with a filter and a cat's eye")]) {
    const it = L.laser(p);
    const chip = L.CHIPS[p.gain];
    const [rl, r2, within] = [Math.sqrt(chip.back), Math.sqrt(chip.front), (2 * chip.n * chip.long) / L.C];
    const home = (L.C / (chip.peak * 1e-9)) * (1 - chip.turn * it.warmer);
    const phase = (nu) => {
      const z = L.compound(r2, it.outside.amplitude(nu), 2 * Math.PI * ((nu * it.outside.round) % 1));
      const need = chip.loss + Math.log(1 / (rl * Math.hypot(z[0], z[1]))) / chip.long;
      const v = (nu - home) * within + (Math.atan2(z[1], z[0]) - p.alpha * (need - it.bare) * chip.long) / (2 * Math.PI);
      return [v - Math.round(v), need + chip.bend * ((L.C / nu) * 1e9 - it.peak) ** 2];
    };
    const [reach, step] = [6 * it.spacing, it.spacing / 200];
    let found = 0;
    let was = phase(it.nu - reach);
    for (let nu = it.nu - reach + step; nu < it.nu + reach; nu += step) {
      const now = phase(nu);
      if (was[0] < 0 && now[0] >= 0 && now[0] - was[0] < 0.5) {
        found++;
        let [lo, hi] = [nu - step, nu];
        for (let k = 0; k < 40; k++) { const mid = (lo + hi) / 2; if (phase(mid)[0] < 0) lo = mid; else hi = mid; }
        assert.ok(it.modes.some((m) => Math.abs(m.nu - hi) < 100), `a mode at ${(nu - it.nu) / 1e9} GHz`);
        assert.ok(phase(hi)[1] > phase(it.nu)[1] - 1e-6, "none needs less than the one that lases");
      }
      was = now;
    }
    assert.ok(found >= 10, `${found} modes`);
  }
});
test("the share of the gain that a strong beam finds, against a million points", () => {
  for (const a of [0.02, 0.5, 1, 7, 29, 31, 400, 5000]) for (const s of [0, 0.3, 30, 3000]) {
    let sum = 0;
    const n = 1e5;
    for (let i = 0; i < n; i++) { // in v = u^(a+1), where the sum has no steep places
      const v = (i + 0.5) / n;
      sum += a / (a + 1) / (1 + s * v ** (1 / (a + 1))) / n;
    }
    near(L.shared(a, s) / sum, 1, s > 1000 ? 0.02 : 1e-3, `a = ${a}, S = ${s}:`);
  }
});
test("the beam between two mirrors comes back as it was, and is gone past the edge", () => {
  const [l, r1, r2, lambda] = [0.1, 0.3, 0.2, 1e-6];
  const it = L.cavityMode(l, r1, r2, lambda, 0.03);
  const [g1, g2] = L.stability(l, r1, r2);
  near(it.first ** 2 / (((lambda * l) / Math.PI) * Math.sqrt(g2 / (g1 * (1 - g1 * g2)))), 1, 1e-9);
  near(it.second ** 2 / (((lambda * l) / Math.PI) * Math.sqrt(g1 / (g2 * (1 - g1 * g2)))), 1, 1e-9);
  assert.equal(L.cavityMode(0.51, 0.3, 0.2, lambda), null);
  assert.equal(L.cavityMode(0.1, Infinity, Infinity, lambda), null);
});
test("a crystal laser starts at its threshold, and more pump never gives less light", () => {
  for (const name of ["Nd:YAG between two mirrors", "Yb:YAG between two mirrors", "Ti:sapphire, tuned by a filter"]) {
    const { threshold } = L.laser(unit(name));
    assert.equal(L.laser({ ...unit(name), pump: 0.999 * threshold }).power, 0, name);
    let last = 0;
    for (const times of [1.01, 1.5, 3, 6]) {
      const { power, round } = L.laser({ ...unit(name), pump: times * threshold });
      assert.ok(power > last && power < times * threshold && round >= power, `${name} at ${times}`);
      last = power;
    }
  }
});
test("a fibre gives out no more photons than go in, and settles where they balance", () => {
  for (const seed of [1e-3, 0.05]) {
    const f = L.fibre({ seed, pump: 6, lambda: 1083.3, length: 3 });
    assert.ok(f.power / 976 * 1083.3 + 2 * f.spill < 6 * 1.12 && f.excited > 0 && f.excited < 0.5);
    assert.ok(f.power > 100 * seed * 0.5);
  }
  assert.ok(L.fibre({ seed: 1e-3, pump: 6, lambda: 1083.3, length: 3 }).spill > 1, "a weak seed leaves much light by chance");
  assert.ok(L.fibre({ seed: 0.09, pump: 0, lambda: 1083.3, length: 3 }).power < 0.09, "without a pump it only takes");
});

// --- lining up and what follows from it ----------------------------------------------------------------------------------------------------------
test("a turned grating lets go of the chip, and a cat's eye does not mind", () => {
  const at = (name, tilt) => L.laser(unit(name, { tilt }));
  assert.ok(at(ECDL, 0.1).feedback < 0.7 * at(ECDL, 0).feedback);
  assert.ok(at(ECDL, 1).threshold > 1.5 * at(ECDL, 0).threshold, "the bare diode is back");
  const eye = "ECDL with a filter and a cat's eye";
  near(at(eye, 1).feedback / at(eye, 0).feedback, 1, 0.02);
});
test("the outer cavity makes the line narrower by the square of what it slows", () => {
  const [bare, long] = [L.laser(unit(BARE)), L.laser(unit(ECDL))];
  assert.ok(long.quantum < bare.quantum / 500);
  assert.ok(L.laser(unit(ECDL, { length: 60 })).quantum < long.quantum / 5);
  near(long.moves.temp * long.slowed / bare.moves.temp, 1, 1e-3);
});

// --- on the bench -------------------------------------------------------------------------------------------------------------------------------
const bench = (params, seconds = 6) => {
  const it = new Bench(params, { random: randomFrom(2) });
  for (let i = 0; i < seconds * 10; i++) it.advance(0.1);
  return it;
};
test("every preset lases, says so, and has its parts", () => {
  for (const name of Object.keys(demo.presets)) {
    const p = set(name);
    const f = bench(p).frame();
    assert.ok(f.works && f.out > 1e-3, name);
    const told = demo.tell(f, p);
    assert.ok(told.figure[0].endsWith("W") && told.rows.every((r) => !/NaN|undefined|Infinity/.test(r.join(" "))), name);
    assert.deepEqual(f.parts.map((it) => it.name), partsOf(p));
  }
});
test("a frame has only finite numbers, also in the dark and at threshold", () => {
  const all = (v, at) => {
    if (typeof v === "number") assert.ok(Number.isFinite(v), `${at} is ${v}`);
    else if (v && typeof v === "object") for (const [k, one] of Object.entries(v)) all(one, `${at}.${k}`);
  };
  for (const name of Object.keys(demo.presets)) for (const seconds of [0, 1, 2]) all(bench(set(name), seconds).frame(), `${name} ${seconds}`);
});
test("it starts dark, and the light comes when the pump is up", () => {
  const it = new Bench(set(ECDL), { random: randomFrom(1) });
  assert.equal(it.frame().works, false);
  it.advance(4);
  assert.equal(it.frame().works, true);
});
test("a sweep of the piezo carries the frequency along, and now and then it jumps", () => {
  const quiet = { hiss: 0, shake: 0, warmth: 0 };
  const jumps = (scan) => {
    const { trace, is } = bench(set(ECDL, { ...quiet, scan }), 16);
    const nu = trace.slice(-240).map((r) => r[1]);
    return [nu.filter((v, i) => i && Math.abs(v - nu[i - 1]) > is.spacing / 2).length, Math.max(...nu) - Math.min(...nu)];
  };
  assert.equal(jumps(0.1)[0], 0);
  assert.ok(jumps(0.1)[1] > 1e9);
  assert.ok(jumps(0.6)[0] >= 2);
});
test("what stands in the way is said", () => {
  const says = (more, words, name = ECDL) => { const p = set(name, more); assert.match(advice(bench(p).frame(), p), words); };
  says({ lens: "off" }, /wide cone/);
  says({ tilt: 1, tune: 785 }, /too little light comes back/);
  says({ current: 10 }, /Below threshold/);
  says({ mirror: "none" }, /mirror behind it/, "Nd:YAG between two mirrors");
  says({ length: 400 }, /walked out sideways/, "Nd:YAG between two mirrors");
  says({ pump: 0.1 }, /to start/, "Nd:YAG between two mirrors");
  says({ aim: "none" }, /picks the wavelength/);
});

test("no setting that the lab allows breaks it", () => {
  const random = randomFrom(7);
  for (let n = 0; n < 400; n++) {
    const gain = demo.params.gain.options?.[Math.floor(random() * 7)]?.[0] ?? ["diode", "coated", "dfb", "chip", "ndyag", "ybyag", "tisa"][Math.floor(random() * 7)];
    const p = { ...own, gain };
    for (const [name, it] of Object.entries(demo.params)) {
      if (name === "gain" || random() < 0.3) continue;
      const list = it.options ?? it.choices;
      if (list) p[name] = list[Math.floor(random() * list.length)][0];
      else {
        const [a, b] = it.limits ? it.limits(p) : [it.min, it.max];
        p[name] = random() < 0.2 ? a : random() < 0.2 ? b : a + (b - a) * random();
      }
    }
    const bench = new Bench(p, { random });
    bench.advance(4);
    const f = bench.frame();
    const told = JSON.stringify(demo.tell(f, p));
    assert.doesNotMatch(told, /NaN|undefined|Infinity/, JSON.stringify(p));
    assert.ok(Number.isFinite(f.power) && f.power >= 0 && f.trace.every((r) => r[1] === null || Number.isFinite(r[1])), JSON.stringify(p));
  }
});
test("a grating too fine for the colour sends nothing back, and says so", () => {
  const p = set(CHIP, { lines: 2000 });
  const f = bench(p).frame();
  assert.equal(f.feedback, 0);
  assert.match(advice(f, p), /too fine/);
  const y = set("Nd:YAG between two mirrors", { end: "grating", lines: 2400 });
  assert.match(advice(bench(y).frame(), y), /too fine/);
});
test("a wide filter beside the line does not hide the mode that lases", () => {
  const it = L.laser(unit("Nd:YAG between two mirrors", { filter: "on", tune: 1066, pass: 3, pump: 10 }));
  assert.ok(it.works);
  near(it.lambda * 1e9, 1064.3, 0.15);
  for (const pass of [0.1, 0.5, 3]) for (const tune of [1063.6, 1064.4, 1065]) { // against every mode there is
    const u = unit("Nd:YAG between two mirrors", { filter: "on", tune, pass });
    const got = L.laser(u);
    let best = Infinity;
    const cost = (nu) => (got.needAt(nu) / 2) * (1 + ((nu - L.C / 1064.2e-9) / got.wide) ** 2);
    for (let m = Math.ceil(L.C / 1067e-9 / got.spacing); m * got.spacing < L.C / 1061e-9; m++) best = Math.min(best, cost(m * got.spacing));
    assert.ok(cost(got.nu) < best * 1.0001 + 1e-9, `${tune} ${pass}`);
  }
});
test("the curve of power shows where light starts, also from below", () => {
  const f = bench(set(ECDL, { current: 10, graph: "power" })).frame();
  assert.equal(f.works, false);
  const { points } = f.curve;
  assert.equal(points[0][1], 0);
  assert.ok(points.at(-1)[1] > 0.02);
});

// --- atom by atom -------------------------------------------------------------------------------------------------------------------------------
const watched = (over, mirrors = [true, true], seconds = 80) => {
  const it = new Lasing(randomFrom(3));
  let [lifted, photons, n] = [0, 0, 0];
  for (let i = 0; i < seconds * 30; i++) {
    it.step(1 / 30, over, mirrors);
    if (i > 600) { n++; lifted += it.lifted; photons += it.photons.length; }
  }
  return { lifted: lifted / n, photons: photons / n, made: it.made };
};
test("a few dozen atoms lase as a laser does: past threshold more pump makes more light and lifts hardly more atoms", () => {
  const [low, just, high] = [watched(0.5), watched(1.5), watched(4)];
  near(low.lifted, 6, 1);
  assert.ok(low.made[0] < 0.4 * low.made[1], "below threshold most light comes by chance");
  assert.ok(high.photons > 2 * just.photons && high.photons > 10 * low.photons);
  assert.ok(high.lifted < 1.25 * FIELD.needed && just.lifted > 0.75 * FIELD.needed);
  assert.ok(high.made[0] > 1.5 * high.made[1]);
  assert.ok(watched(4, [false, false]).photons < 0.5 * high.photons, "without mirrors the light leaves at once");
});
test("a stimulated photon goes the way of the one that made it, from the same place", () => {
  const it = new Lasing(randomFrom(5));
  let seen = 0;
  for (let i = 0; i < 1200; i++) {
    const was = it.made[0];
    it.step(1 / 30, 3, [true, true]);
    const fresh = it.photons.filter((p) => !p.chance);
    if (it.made[0] > was) for (const p of fresh.slice(-(it.made[0] - was))) { seen++; assert.ok(it.photons.some((q) => q !== p && q.way === p.way && Math.abs(q.x - p.x) < 1e-9)); }
  }
  assert.ok(seen > 20);
});
test("at threshold as many atoms are lifted as make good a round trip", () => {
  near(2 * FIELD.needed * 2 * FIELD.near * CHANCE, -Math.log(1 - FIELD.out), 1e-12);
  assert.equal(eased(0.8), 0.8);
  assert.ok(eased(30) < 2.7);
});

// --- by hand -----------------------------------------------------------------------------------------------------------------------------------
/** A state as the kit gives it to a hand, and a view that keeps what was set. */
const table = (params) => {
  const it = { params: { ...params }, keep: {}, w: 960, h: 620, head: 0, room: 0, hands: true, t: 9, theme: {} };
  it.frame = bench(params).frame();
  return [it, { set: (more) => Object.assign(it.params, more) }];
};
const drag = (state, view, from, to) => {
  assert.ok(hand.down(from, state, view), "something is there");
  hand.move({ x: (from.x + to.x) / 2, y: (from.y + to.y) / 2 }, state, view);
  hand.move(to, state, view);
  hand.up(to, state, view);
};
/** Where the tray has a part: found by pointing, as a hand would. */
const inTray = (state, id) => {
  const { tray: [x, y, w, h] } = layout(state);
  for (let i = x + 4; i < x + w; i += 6) for (let j = y + 4; j < y + h; j += 6) {
    hand.over({ x: i, y: j }, state);
    if (state.keep.near === `tray ${id}`) return { x: i, y: j };
  }
  throw new Error(`no ${id} in the tray`);
};
test("a part goes on when it is dragged from the tray or tapped, and off when it is pulled away", () => {
  const [state, view] = table(set(ECDL));
  const { bench: [x, y, w, h] } = layout(state);
  const on = { x: x + w / 2, y: y + h / 2 };
  drag(state, view, inTray(state, "filter"), on);
  assert.equal(state.params.filter, "on");
  const taper = inTray(state, "taper");
  drag(state, view, taper, taper);
  assert.equal(state.params.amp, "taper");
  drag(state, view, inTray(state, "coupler"), on);
  assert.equal(state.params.end, "coupler");
  drag(state, view, inTray(state, "eye"), { x: 500, y: 600 });
  assert.equal(state.params.end, "coupler", "dropped beside the bench it goes back");
  const lens = stand(state).places.lens;
  drag(state, view, { x: lens.x, y: lens.y }, { x: lens.x + 70, y: lens.y + 20 });
  assert.equal(state.params.lens, "on", "let go on the bench it goes back to its place");
  drag(state, view, { x: lens.x, y: lens.y }, { x: lens.x, y: 500 });
  assert.equal(state.params.lens, "off");
});
test("the same on a page: a pointer takes parts from the tray that is drawn, and pulls them off again", async () => {
  parse('<body><div id="a"></div></body>');
  const view = mount($("a"), "laser", { seed: 2, buttons: true });
  settle([$("a")]);
  await pass(5);
  const { canvas, room, head, keep } = view.main;
  const state = () => ({ params: view.params, frame: view.shown.frame, w: canvas.clientWidth, h: canvas.clientHeight, hands: true, room, head, keep: {} });
  const go = async (...way) => {
    const at = ({ x, y }) => ({ clientX: x, clientY: y, pointerId: 1, pointerType: "mouse", button: 0 });
    canvas.fire("pointerdown", at(way[0]));
    for (const to of way.slice(1)) { canvas.fire("pointermove", at(to)); await pass(1); }
    canvas.fire("pointerup", at(way.at(-1)));
    await pass(3);
  };
  const { bench: [x, y, w, h] } = layout(state());
  const on = { x: x + w * 0.6, y: y + h * 0.4 };
  await go(inTray(state(), "filter"), { x: 90, y: 80 }, on);
  assert.equal(view.params.filter, "on");
  await go(inTray(state(), "ndyag"), { x: 90, y: 80 }, on);
  assert.equal(view.params.gain, "ndyag");
  await go(inTray(state(), "back"), { x: 90, y: 80 }, on);
  assert.equal(view.params.mirror, "flat");
  const { filter } = stand(state()).places;
  await go(filter, { x: filter.x + 9, y: filter.y + 30 }, { x: filter.x, y: 190 });
  assert.equal(view.params.filter, "off");
  assert.equal(keep.held, null);
  view.destroy();
});
test("a crystal has no place for a lens, and a chip none for a mirror behind it", () => {
  assert.deepEqual(TRAY.map(([id]) => id).filter((id) => !fits(id, "ndyag")), ["lens", "eye"]);
  assert.deepEqual(TRAY.map(([id]) => id).filter((id) => !fits(id, "diode")), ["back", "gate", "locker", "octave", "ktp", "mgln"]);
  for (const [id] of TRAY) for (const gain of ["diode", "ndyag", "dfb"]) if (fits(id, gain)) assert.ok(used(id, { ...own, gain, ...putting(id, { ...own, gain }) }), id);
  const [state, view] = table(set("Nd:YAG between two mirrors"));
  const { bench: [x, y, w, h] } = layout(state);
  const before = { ...state.params };
  hand.down(inTray(state, "lens"), state, view);
  hand.move({ x: x + w / 2, y: y + h / 2 }, state, view);
  assert.match(state.keep.held.no, /Only a chip/, "it comes along, and says why it has no place");
  hand.up({ x: x + w / 2, y: y + h / 2 }, state, view);
  assert.deepEqual(state.params, before);
});
test("the far mirror slides along the rail, and the arrow keys tune and turn", () => {
  const [state, view] = table(set(ECDL));
  const end = stand(state).places.end;
  drag(state, view, { x: end.x, y: end.y }, { x: end.x + 60, y: end.y });
  assert.ok(state.params.length > 20);
  hand.key("ArrowRight", state, view);
  hand.key("ArrowUp", state, view);
  near(state.params.piezo, 0.01, 1e-9);
  near(state.params.tilt, 0.01, 1e-9);
});
test("the still picture has the parts, the numbers and nothing that is no number", () => {
  const svg = still(demo, { width: 960, height: 620, time: 6 });
  assert.match(svg, /^<svg/);
  assert.match(svg, /nm</);
  assert.doesNotMatch(svg, /NaN|undefined/);
});
test("after switching on, the light settles where it runs, and swings as often as is said", () => {
  for (const name of ["Nd:YAG between two mirrors", "Yb:YAG between two mirrors", BARE]) {
    const { over, life } = L.laser(unit(name));
    const { omega, damp } = L.swings(over, life);
    const from = life.atom * 1.2 * Math.log(over / (over - 1)) + 2.5 / damp;
    const run = L.switchOn(over, life, from + 60 / omega, 6000).filter(([t]) => t > from);
    const over1 = run.map(([t, , s]) => [t, s / (over - 1) - 1]);
    const ups = over1.filter(([, v], i) => i && v >= 0 && over1[i - 1][1] < 0).map(([t]) => t);
    near((ups.at(-1) - ups[0]) / (ups.length - 1) / (2 * Math.PI / omega), 1, 0.02, name);
    near(L.switchOn(over, life, from + 12 / damp, 50).at(-1)[2] / (over - 1), 1, 1e-3, name);
  }
});
test("photons glide between two looks at the laser, turn at the mirrors, and nothing is worked out twice", () => {
  const it = new Lasing(randomFrom(4));
  for (let i = 0; i < 300; i++) it.step(1 / 30, 3, [true, true]);
  const most = (1.0001 * FIELD.speed) / 30 / 10;
  for (let i = 0; i < 90; i++) {
    it.step(1 / 30, 3, [true, true]);
    const seen = Array.from({ length: 11 }, (_, u) => it.frame(u / 10).photons);
    for (let u = 1; u <= 10; u++) seen[u].forEach(([x, , way, , gone], k) => {
      assert.ok(Math.abs(x - seen[u - 1][k][0]) < most, "no leaps");
      if (!gone) assert.ok(x > FIELD.back - 1e-9 && x < FIELD.front + 1e-9 && way === Math.sign(way));
    });
    assert.deepEqual(seen[10], it.frame().photons);
  }
  const p = set("Yb:YAG between two mirrors", { graph: "power" });
  const lab = new Bench(p, { random: randomFrom(1) });
  lab.advance(6);
  const points = lab.frame().curve.points;
  lab.advance(1 / 60);
  assert.equal(lab.frame().curve.points, points);
  assert.equal(points.length, 33);
});
