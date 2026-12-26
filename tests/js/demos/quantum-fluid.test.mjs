// js/fluid.js and the demo of it: against an independent calculation (tests/reference/fluid.py), against what is known of sound and vortices, and
// whether what the demo says is what it does.
//
//     node tests/js/demos/quantum-fluid.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { CORE, Directions, Fluid, bessel, fastestFading, likeness, longestStep, rubidium, soundAt, steadyGains } from "../../../js/fluid.js";
import { find } from "../../../demos/all.js";
import { defaults, settle } from "../../../demos/kit/define.js";
import { Run, randomFrom } from "../../../demos/kit/run.js";
import { Stirred, gridFor, startOf } from "../../../demos/quantum-fluid.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const share = (a, b, tolerance, words = "") => near(a / b, 1, tolerance, `${words} ${a} against ${b}:`);
const sum = (a) => a.reduce((s, v) => s + v, 0);
const mean = (a) => sum(a) / a.length;

// --- against NumPy ----------------------------------------------------------------------------------------------------------------------
const D = (2 * Math.PI) / 32;
const over = (g, f) => {
  const { x } = g.grid;
  return Float64Array.from({ length: g.n * g.n }, (_, q) => f(x[Math.floor(q / g.n)], x[q % g.n]));
};
const { cos, sin } = Math;
/** The uneven wave that tests/reference/fluid.py starts from, on 64 × 64 points half a healing length apart. */
function uneven() {
  const g = new Fluid({ n: 64, dx: 0.5, dt: 0.05 });
  g.psi.re.set(over(g, (x, y) => 0.55 + 0.4 * cos(D * x) * cos(2 * D * y) + 0.3 * sin(D * y + 0.4)));
  g.psi.im.set(over(g, (x, y) => 0.5 * sin(2 * D * x + 0.3) + 0.35 * cos(D * (x + y))));
  g.block(over(g, (x, y) => 0.8 * cos(D * x + 0.2) * sin(D * y)));
  return g;
}
const REFERENCE = {
  after: [[0.1619313718046546, 0.6075964137401683], [0.8097221885760252, -0.22372299102648646], [-0.5478863631647343, 0.2238285080547895]],
  warm: [[0.1630390280113803, 0.6111845893901333], [0.7872107525669353, -0.18190912639029286], [-0.5660643046746722, 0.26335814824531445]],
  spectra: {
    sound: [42.910554046545386, 79.4572188908755, 2.1341576419665373, 0.26845731003651724],
    vortical: [1.7932575607589514, 8.912656604329307, 0.8249140228908884, 0.14949399056942886],
    pressure: [4.7110730184838445, 7.041413168780933, 1.233748467897874, 0.5563033782134328],
  },
  directions: {
    0.05: { vortical: 0.2168030543, sound: 1.395212847, pressure: 0.04845546776 },
    0.4: { vortical: 10.57635999, sound: 58.1656352, pressure: 6.88054233 },
    1.3: { vortical: 1.366356542, sound: 1.710847557, pressure: 1.470752801 },
    4.0: { vortical: 0.09654703805, sound: 0.1053874856, pressure: 0.06762701302 },
  },
  phase: {
    0.05: { vortical: 0.08343678638, sound: 1.264184469, pressure: 0.6518110299, kinetic: 0.5650666091 },
    0.4: { vortical: 3.823672847, sound: 39.77808381, pressure: 5.877321452, kinetic: 55.23799608 },
    1.3: { vortical: 1.243437544, sound: 10.18195337, pressure: 1.10369632, kinetic: 12.85589967 },
    4.0: { vortical: 0.05664418359, sound: 0.2076235654, pressure: 0.08757264279, kinetic: 0.1879974176 },
  },
  flux: {
    0.3: { held: 1.8388054292104434, up: 0.000704554947564405, pressure: 0.017944366693743663, beams: -0.2485179518931176, loop: -0.09593928212669392 },
    0.6: { held: 5.844005256126457, up: 0.013191901494928625, pressure: -0.12177684814033096, beams: -0.46797420314186555, loop: -0.3680297018064229 },
  },
};
test("the steps, the spectra and the budget are those of an independent calculation", () => {
  for (const [name, gamma] of [["after", 0], ["warm", 0.05]]) {
    const g = uneven();
    // Two half steps in a row are one whole one, but not quite where a warm cloud changes the density meanwhile.
    if (gamma) g.warm(gamma);
    for (let i = 0; i < 40; i += gamma ? 1 : 8) g.run(gamma ? 1 : 8);
    [[3, 7], [30, 41], [63, 0]].forEach(([i, j], m) => {
      near(g.psi.re[64 * i + j], REFERENCE[name][m][0], 1e-9, name);
      near(g.psi.im[64 * i + j], REFERENCE[name][m][1], 1e-9, name);
    });
    if (gamma) continue;
    const s = g.spectra();
    for (const [part, values] of Object.entries(REFERENCE.spectra)) [1, 2, 5, 9].forEach((ring, m) => share(s[part][ring], values[m], 1e-8, part));
  }
  const g = uneven();
  g.control.set(over(g, (x, y) => 0.2 * sin(2 * D * x) * cos(D * y - 0.5)));
  for (let q = 0; q < g.V.length; q++) g.V[q] += g.control[q];
  // The reference takes the stresses from their formula and this from how the wave changes, on a grid half as fine: they meet as far as that resolves.
  g.flux([0.3, 0.6]).forEach(({ K, ...it }) => {
    for (const [name, v] of Object.entries(it)) near(v, REFERENCE.flux[K][name], 2e-5 * REFERENCE.flux[K].held, `${name} at ${K}`);
  });
});

test("spectra at any wave number are the means over all directions, with the phase of the atoms and without", () => {
  near(bessel(0, 5), -0.17759677131433830435, 1e-12);
  near(bessel(2, 20), -0.16034135192299815017, 1e-12);
  near(bessel(2, 12), bessel(2, 12 - 1e-9), 1e-8);
  const g = uneven();
  for (let i = 0; i < 40; i += 8) g.run(8);
  const k = Object.keys(REFERENCE.phase).map(Number);
  const ways = new Directions(64, 0.5, k);
  for (const [name, phase] of [["directions", false], ["phase", true]]) {
    const s = g.spectraAt(ways, { phase });
    k.forEach((v, i) => Object.entries(REFERENCE[name][v]).forEach(([part, wanted]) => share(s[part][i], wanted, 2e-4, `${part} at ${v}`)));
  }
  assert.throws(() => new Directions(64, 0.5, [7]), RangeError);
  assert.throws(() => g.spectraAt(new Directions(32, 0.5, [1])), RangeError);
});
test("what lies under such a spectrum is the energy, in the rings' sums and in the phase's parts alike, and what two parts make together adds up to nothing", () => {
  const g = new Fluid({ n: 128, box: 100 });
  g.imprint([{ x: -20, y: 5, sign: 1 }, { x: 10, y: -20, sign: -1 }, { x: 25, y: 25, sign: 1 }]);
  g.shake({ strong: 0.3, k: 0.25, random: randomFrom(1) });
  g.run(100);
  const k = Array.from({ length: 270 }, (_, i) => 0.0101 * (i + 0.5));
  const under = (part) => sum(part) * 0.0101;
  const ways = new Directions(g.n, g.dx, k);
  const [a, b, rings] = [g.spectraAt(ways), g.spectraAt(ways, { phase: true }), g.spectra()];
  for (const part of ["vortical", "sound", "pressure"]) {
    share(under(a[part]), a.energies[part], 0.01, part);
    share(under(b[part]), a.energies[part], 0.05, `${part} with its phase`); // some of it is at larger k then
    share(sum(rings[part]) * rings.dk, a.energies[part], 0.01, `${part} in rings`);
    // From 0.3 on there are many waves to a ring, and the walls' images far away change little.
    const [low, high] = [0.3, 1.2];
    share(under(a[part].filter((_, i) => k[i] > low && k[i] < high)), sum(rings[part].filter((_, i) => rings.k[i] > low && rings.k[i] < high)) * rings.dk, 0.13, `${part} between`);
  }
  assert.ok(Math.max(...b.coupling) > 0 && Math.min(...b.coupling) < 0);
  near(under(b.coupling), 0, 0.01 * under(b.kinetic));
  // Also where the whole box flows, with no walls to stop at: the parts are those of the box, and none of them is lost beyond it.
  const all = new Fluid({ n: 32, dx: 1, dt: 0.1 });
  const { x } = all.grid;
  for (let i = 0, q = 0; i < 32; i++) for (let j = 0; j < 32; j++, q++) [all.psi.re[q], all.psi.im[q]] = [Math.cos((2 * Math.PI * x[i]) / 32) + 0.2 * Math.cos((4 * Math.PI * x[j]) / 32), Math.sin((2 * Math.PI * x[i]) / 32)];
  const fine = Array.from({ length: 312 }, (_, i) => 0.01 * (i + 0.5));
  const c = all.spectraAt(new Directions(32, 1, fine), { phase: true });
  for (const part of ["vortical", "sound"]) share(sum(c[part]) * 0.01, c.energies[part], 0.08, part);
  near(sum(c.coupling) * 0.01, 0, 0.02 * sum(c.kinetic) * 0.01);
});

// --- against what is known ----------------------------------------------------------------------------------------------------------------
/** A fluid without walls, with a ripple of one wave number along x: `at(g)` reads how high it is now. */
function rippling(m, high = 0.002) {
  const g = new Fluid({ n: 64, dx: 1, dt: 0.1 });
  const k = m * g.grid.dk;
  const along = over(g, (x) => cos(k * x));
  g.psi.re.set(along.map((v) => Math.sqrt(1 + high * v)));
  return { g, k, at: () => (2 * along.reduce((s, v, q) => s + v * (g.psi.re[q] ** 2 + g.psi.im[q] ** 2), 0)) / along.length / high };
}
const frequency = (k) => Math.sqrt(k * k * (1 + (k * k) / 4)); // Bogoliubov's
test("sound swings at Bogoliubov's frequency", () => {
  for (const m of [2, 6, 14]) {
    const { g, k, at } = rippling(m);
    for (let i = 0; i < 60; i++) {
      g.run(3);
      near(at(), cos(frequency(k) * g.t), 0.03, `k = ${k} at ${g.t}:`);
    }
  }
});
test("the loop makes sound fade at the rate that was asked for, and grow where the rate is below zero", () => {
  for (const [m, rate] of [[3, 0.05], [3, -0.03], [7, 0.1]]) {
    const { g, k, at } = rippling(m, 0.0005);
    g.cool({ rate: () => rate, every: 1 });
    const w = Math.sqrt(frequency(k) ** 2 - rate ** 2);
    g.run(1);
    for (let i = 0; i < 40; i++) {
      g.run(5);
      near(at(), Math.exp(-rate * g.t) * (cos(w * g.t) + (rate / w) * sin(w * g.t)), 0.03 * Math.max(Math.exp(-rate * g.t), 1), `k = ${k} at ${g.t}:`);
    }
  }
});
test("a loop that answers late cools and feeds in turns: sound fades at the rate Γ cos(ωT)", () => {
  for (const turns of [0, 0.25, 0.5, 0.75, 1, 1.5]) {
    const { g, k } = rippling(8, 0.0005);
    const energy = () => ((s) => sum(s.sound) + sum(s.squeezed) + sum(s.pressure))(g.spectra());
    const [rate, w, look] = [0.003, frequency(k), 0.2];
    const delay = Math.round((turns * 2 * Math.PI) / w / look);
    g.cool({ rate: () => rate, every: 2, delay });
    // A change is that between two looks and its answer is held for one more, which makes the loop one look later. Nothing acts before.
    const T = (delay + 1) * look;
    g.run(Math.round(T / 0.1) + 80);
    const [before, start] = [energy(), g.t];
    g.run(300);
    near(Math.log(energy() / before) / (-2 * (g.t - start)), rate * cos(w * T), 0.07 * rate, `${turns} turns late:`);
  }
});
test("a step in time may be as long as longestStep, and a longer one stirs up a fluid at rest", () => {
  near(longestStep(1), 0.2657, 1e-4);
  for (const dx of [0.5, 1, 1.12]) {
    const wildest = (share) => {
      const g = new Fluid({ n: 32, dx });
      assert.ok(g.dt < longestStep(dx));
      g.dt = share * longestStep(dx);
      g.warm(0); // which works the kinetic phases out anew
      const random = randomFrom(3);
      for (let q = 0; q < g.psi.re.length; q++) g.psi.re[q] = 1 + 1e-3 * (random() - 0.5);
      g.run(Math.round(400 / dx ** 2));
      return Math.max(...g.psi.re.map((a, q) => Math.abs(a * a + g.psi.im[q] ** 2 - 1)));
    };
    const [short, long] = [wildest(0.97), wildest(1.05)];
    assert.ok(short < 0.02 && long > 0.2, `dx = ${dx}: ${short} and ${long}`);
  }
});
test("fastestFading is where a loop that looks now and then begins to feed what it should cool", () => {
  // One wave between two looks, exactly: x'' = −w²x − F, with F as the last look left it.
  const left = (w, time, rate, followed) => {
    const [c, s] = [cos(w * time), sin(w * time)];
    let [x, v, before] = [1, 0, 1];
    for (let i = 0; i < 4000; i++) {
      const force = 2 * rate * (followed ? v : (x - before) / time);
      before = x;
      [x, v] = [x * c + (v * s) / w - (force * (1 - c)) / w ** 2, v * c - x * w * s - (force * s) / w];
    }
    return Math.hypot(x, v / w);
  };
  for (const [followed, turns] of [[false, [0.1, 0.8, 1.5]], [true, [0.1, 1.5, 3]]]) {
    for (const a of turns) {
      const [w, time] = [1.7, a / 1.7];
      const most = fastestFading(w, time, followed);
      assert.ok(left(w, time, 0.95 * most, followed) < 0.5 && !(left(w, time, 1.05 * most, followed) < 1), `${a}: ${most}`);
    }
    assert.equal(fastestFading(1, followed ? 3.2 : 1.6, followed), 0);
  }
});
test("however fast sound is asked to fade, the loop feeds none of it", () => {
  for (const m of [2, 6, 14, 20, 26, 31]) {
    const { g } = rippling(m, 0.0005);
    const energy = () => ((s) => sum(s.sound) + sum(s.squeezed) + sum(s.pressure))(g.spectra());
    g.cool({ rate: () => 100, every: 5 });
    const before = energy();
    g.run(500);
    assert.ok(energy() < 1.02 * before, `wave ${m}: ${energy() / before}`);
  }
});
test("energy and atoms stay, and the loop's work is the energy that goes", () => {
  const g = new Fluid({ n: 128, box: 108 });
  g.imprint([{ x: -20, y: 5, sign: 1 }, { x: 10, y: -20, sign: -1 }, { x: 25, y: 25, sign: 1 }]);
  g.shake({ strong: 0.3, k: 0.25, random: randomFrom(1) });
  const [e, n] = [g.energy(), g.atoms()];
  g.run(800);
  near(g.energy(), e, 0.02);
  share(g.atoms(), n, 1e-10);
  g.cool({ rate: (k) => 0.05 * Math.exp(-((k / 0.75) ** 6)) });
  g.run(400);
  const gone = g.energy() - e;
  assert.ok(gone < -20);
  share(g.work, gone, 0.04);
});
test("a loop goes on when it is changed: told the same again it does the same, and a new rate leaves no gap", () => {
  const start = (delay) => {
    const { g } = rippling(3, 0.01);
    const cool = (more) => g.cool({ rate: () => 0.05, every: 4, delay, ...more });
    cool();
    return { g, cool };
  };
  for (const delay of [0, 2]) {
    const [still, told] = [start(delay), start(delay)];
    for (let i = 0; i < 60; i++) {
      for (const { g } of [still, told]) g.run(1);
      told.cool();
    }
    assert.deepEqual([told.g.psi, told.g.control], [still.g.psi, still.g.control]);
    share(told.g.work, still.g.work, 1e-9);
    // What is held stays until the next look, no deeper than it may be from now on.
    const held = still.g.control.slice();
    const top = Math.max(...held);
    assert.ok(top > 1e-3);
    still.cool({ rate: () => 0.08 });
    assert.deepEqual(still.g.control, held);
    for (let i = 0; i < 60; i++) {
      still.cool({ rate: () => 0.08 + 1e-3 * (i % 2) }); // as from a slider that is drawn along
      still.g.run(1);
      assert.ok(still.g.control.some((v) => v !== 0), "no gap");
    }
    const most = Math.max(...still.g.control) / 2;
    still.cool({ most });
    assert.ok(still.g.control.every((v) => Math.abs(v) <= most));
    // Other looks and another delay: it goes by the time that has really passed, so nothing jumps.
    const { g, cool } = told;
    g.run(3);
    const before = Math.max(...g.control.map(Math.abs));
    cool({ every: 1, delay: delay + 1 });
    for (let i = 0; i < 12; i++) assert.ok(Math.max(...g.run(1).control.map(Math.abs)) < 2.5 * before);
    g.cool(null);
    assert.ok(g.control.every((v) => v === 0));
  }
});
test("vortices are found where they were put, with their signs, and flow along the walls and never through them", () => {
  const g = new Fluid({ n: 128, box: 108 });
  const put = [{ x: -30, y: 12, sign: 1 }, { x: 4, y: 40, sign: 1 }, { x: 22, y: -33, sign: -1 }, { x: -41, y: -40, sign: 1 }];
  g.imprint(put);
  const found = g.vortices();
  assert.equal(found.length, 4);
  for (const v of put) assert.ok(found.some((w) => w.sign === v.sign && Math.hypot(w.x - v.x, w.y - v.y) < 0.8), JSON.stringify(found));
  near(likeness(found), 0.75, 0.26);
  // Two points in from the wall, the current across it against the one along it.
  const { n, psi: { re, im } } = g;
  const [i, from] = [10 + 3, 10];
  let [across, along] = [0, 0];
  for (let j = from + 8; j < n - from - 8; j++) {
    const q = i * n + j;
    const j_ = (s) => (re[q] * (im[q + s] - im[q - s]) - im[q] * (re[q + s] - re[q - s])) / 2;
    across += j_(n) ** 2;
    along += j_(1) ** 2;
  }
  assert.ok(across < 0.05 * along, `${across} against ${along}`);
});
test("a pair of vortices runs at 1/d, and its energy at large k is that of two cores", () => {
  const g = new Fluid({ n: 128, box: 108 });
  g.imprint([{ x: 0, y: -8, sign: 1 }, { x: 0, y: 8, sign: -1 }]);
  g.run(80);
  const place = () => mean(g.vortices().map((v) => v.x));
  const from = place();
  g.run(800);
  // Slower than 1/d by what the mirror images in the walls above and below do, which come in rows two boxes apart.
  const row = (d) => (Math.PI / 216) / Math.tan((Math.PI * d) / 216);
  share(Math.abs(place() - from) / 200, row(16) - row(92), 0.04);
  // One core by itself: ε = πkG², with G the integral of J₁(kr) under the root of the density. The two do not interfere where kd is large, on average.
  const bessel = (z) => {
    let s = 0;
    for (let i = 0; i < 400; i++) s += cos(((i + 0.5) / 400) * Math.PI - z * sin(((i + 0.5) / 400) * Math.PI));
    return s / 400;
  };
  const core = (k) => {
    let G = 1 / k;
    for (let r = 0.02; r < 40; r += 0.04) G -= (1 - r / Math.sqrt(r * r + CORE)) * bessel(k * r) * 0.04;
    return Math.PI * k * G * G;
  };
  const s = g.spectra();
  const band = [...s.k.keys()].filter((i) => s.k[i] > 0.8 && s.k[i] < 1.7);
  share(sum(band.map((i) => s.vortical[i])), 2 * sum(band.map((i) => core(s.k[i]))), 0.12);
  // The tail of cores falls as k^−3.
  near(Math.log(core(4) / core(8)) / Math.log(0.5), -3, 0.25);
});
test("for the same fading of sound the loop pulls a pair together far more slowly than a warm cloud", () => {
  const closing = (act) => {
    const g = new Fluid({ n: 128, box: 108 });
    g.imprint([{ x: 0, y: -7, sign: 1 }, { x: 0, y: 7, sign: -1 }]);
    g.run(40);
    const wide = () => Math.abs(g.vortices()[0].y - g.vortices()[1].y);
    const before = wide();
    act(g);
    g.run(800);
    return before - wide();
  };
  const [loop, warm] = [closing((g) => g.cool({ rate: () => 0.05 })), closing((g) => g.warm(0.05))];
  assert.ok(loop > 0.1 && loop < 1.5 && warm > 3.5 * loop, `${loop} and ${warm}`);
});
test("what feeds the large scales adds up to how fast they gain", () => {
  const g = new Fluid({ n: 128, box: 108, dt: 0.1 });
  g.imprint(startOf({ start: "groups", vortices: 32, groups: 2 }, randomFrom(2)).map((v) => ({ ...v, x: 108 * v.x, y: 108 * v.y })));
  g.shake({ strong: 0.2, k: 0.25, random: randomFrom(1) });
  g.cool({ rate: (k) => 0.05 * Math.exp(-((k / 0.75) ** 6)) });
  g.run(100);
  const scales = [0.06, 0.12, 0.25, 0.5];
  const start = g.flux(scales);
  let last = start;
  const given = scales.map(() => 0);
  for (let i = 0; i < 40; i++) {
    g.run(1);
    const now = g.flux(scales);
    const rate = (it) => it.up + it.pressure + it.beams + it.loop;
    now.forEach((it, j) => (given[j] += 0.05 * (rate(it) + rate(last[j]))));
    last = now;
  }
  last.forEach((it, j) => near(it.held - start[j].held, given[j], 0.02 * Math.abs(given[j]) + 1e-3 * 4, `K = ${it.K}`));
});
test("with a camera, waves end up as warm as the noise, the light and the filter make them", () => {
  // Every wave by itself is an oscillator that is kicked, watched and steered, for which the answer is known.
  const [light, efficiency, blur, atoms, rate] = [0.001, 0.5, 1.5, 128, 0.04]; // many atoms and little light, so that they stay cold enough for waves not to meet
  const g = new Fluid({ n: 64, dx: 1, dt: 0.25 });
  g.cool({ rate: () => rate, every: 2, camera: { light, efficiency, blur, atoms }, random: randomFrom(3) });
  g.run(1500);
  const { grid } = g;
  const seen = new Map();
  const z = grid.room();
  for (let i = 0; i < 700; i++) {
    g.run(12);
    for (let q = 0; q < grid.size; q++) [z.re[q], z.im[q]] = [g.psi.re[q] ** 2 + g.psi.im[q] ** 2, 0];
    grid.forward(z);
    for (let q = 0; q < grid.size; q++) if (grid.ring[q] > 1 && grid.ring[q] < 6) seen.set(q, (seen.get(q) ?? 0) + (z.re[q] ** 2 + z.im[q] ** 2) / grid.size / 700);
  }
  const wanted = (k) => {
    const w2 = frequency(k) ** 2;
    const soft = Math.exp(-(k * k * blur * blur) / 2);
    const [kicks, noise] = [light * k ** 4 * soft ** 2, 1 / (4 * efficiency * light * atoms ** 2 * soft ** 2)];
    const b = Math.sqrt(w2 * w2 + kicks / noise) - w2;
    const a = Math.sqrt(2 * b);
    // The true place and speed x and p, and the filter's y and v: ẋ = p, ṗ = −ω²x − 2Γv + kicks, ẏ = v + a(x − y + noise), v̇ = −ω²y − 2Γv + b(x − y + noise).
    const A = [[0, 1, 0, 0], [-w2, 0, 0, -2 * rate], [a, 0, -a, 1], [b, 0, -w2 - b, -2 * rate]];
    const Q = [[0, 0, 0, 0], [0, kicks, 0, 0], [0, 0, a * a * noise, a * b * noise], [0, 0, a * b * noise, b * b * noise]];
    let S = A.map(() => [0, 0, 0, 0]);
    for (let i = 0; i < 40000; i++) S = S.map((row, m) => row.map((v, n) => v + 0.02 * (Q[m][n] + sum(A[m].map((c, l) => c * S[l][n] + A[n][l] * S[m][l])))));
    return S[0][0];
  };
  const rings = [2, 3, 4, 5].map((r) => [...seen].filter(([q]) => grid.ring[q] === r));
  for (const ring of rings) share(mean(ring.map(([, v]) => v)), mean(ring.map(([q]) => wanted(Math.sqrt(grid.k2[q])))), 0.3, "warmth");
});
test("the camera's filter has the gains that its equation settles to, and no light is too strong for it", () => {
  for (const w of [0.3, 1, 2, 3.5]) {
    for (const time of [0.5, 0.8, 1.7]) {
      const [c, s] = [Math.cos(w * time), Math.sin(w * time)];
      for (const known of [0.1, 1, 10, 300]) {
        // How unsure it is of the place, of both together and of the speed, before a picture. The noise of a picture is 1.
        let [a, b, d, gains] = [1, 0, 1, []];
        for (let i = 0; i < 3000; i++) {
          gains = [a / (a + 1), b / (a + 1)];
          const [x, y, z] = [a - gains[0] * a, b - gains[0] * b, d - gains[1] * b + (known * time) ** 2]; // a picture, and a kick
          [a, b, d] = [c * c * x + (2 * c * s * y) / w + (s * s * z) / w ** 2, -c * w * s * x + (c * c - s * s) * y + (c * s * z) / w, (w * s) ** 2 * x - 2 * w * s * c * y + c * c * z];
        }
        const [place, speed] = steadyGains(w, time, known);
        near(place, gains[0], 1e-9);
        near(speed, gains[1], 1e-9 * Math.max(1, Math.abs(gains[1])));
      }
    }
  }
  const b = Math.sqrt(0.7 ** 4 + 0.4 ** 2) - 0.7 ** 2; // looks in quick succession
  const [place, speed] = steadyGains(0.7, 1e-4, 0.4);
  share(place, Math.sqrt(2 * b) * 1e-4, 1e-3);
  share(speed, b * 1e-4, 1e-3);
  for (const [light, trust] of [[1, 1], [3, 1], [10, 1], [3, 10]]) {
    const g = new Fluid({ n: 64, dx: 1, dt: 0.25 });
    const [blur, before] = [3, g.energy()];
    g.cool({ rate: () => 0.05, every: 4, camera: { light, efficiency: 1, blur, atoms: 20, trust }, random: randomFrom(3) });
    g.run(400);
    const heat = (light / (8 * Math.PI * blur ** 4)) * g.t * g.atoms();
    assert.ok(g.energy() - before < 0.5 * heat, `${light}, ${trust}: ${g.energy() - before} of ${heat}`);
  }
});
test("light in waves shakes sound of its own length up, in step with it", () => {
  const g = new Fluid({ n: 64, dx: 1, dt: 0.1 });
  const k = 5 * g.grid.dk;
  const w = soundAt(k);
  const h = 2e-5;
  g.sway((t) => [{ kx: k, height: h * sin(w * t), phase: 0.4 }]);
  const along = over(g, (x) => cos(k * x + 0.4));
  // δn'' = −w²δn − k²V, so the ripple is h k²/2w (t cos wt − sin wt / w).
  for (let i = 0; i < 20; i++) {
    g.run(30);
    const high = (2 * along.reduce((s, v, q) => s + v * (g.psi.re[q] ** 2 + g.psi.im[q] ** 2), 0)) / along.length;
    near(high, ((h * k * k) / (2 * w)) * (g.t * cos(w * g.t) - sin(w * g.t) / w), 0.03 * ((h * k * k) / (2 * w)) * g.t, `at ${g.t}`);
  }
  // A leaning potential pulls everything the same way: the current grows as −tilt·t.
  const box = new Fluid({ n: 64, dx: 1, dt: 0.1, box: 44 });
  box.sway(() => [{ tilt: [0.001, 0] }]);
  box.run(5);
  const { re, im } = box.psi;
  const q = 32 * 64 + 32;
  near((re[q] * (im[q + 64] - im[q - 64]) - im[q] * (re[q + 64] - re[q - 64])) / 2, -0.001 * box.t, 2e-5);
});
test("a rate can go by the direction of a wave, and a loop that only switches is on, off or the other way round, and cools if its light is weak", () => {
  for (const [m, way] of [["along", 1], ["across", 0]]) {
    const { g } = rippling(4, 0.0005);
    const energy = () => ((s) => sum(s.sound) + sum(s.squeezed) + sum(s.pressure))(g.spectra());
    g.cool({ rate: (k, kx, ky) => (Math.abs(way ? kx : ky) > 1e-9 ? 0.05 : 0) });
    const before = energy();
    g.run(400);
    share(energy() / before, way ? Math.exp(-0.1 * 40) : 1, 0.2, m);
  }
  const left = (most) => {
    const g = new Fluid({ n: 64, box: 50 });
    g.shake({ strong: 0.3, k: 0.3, random: randomFrom(2) });
    const energy = () => ((s) => sum(s.sound) + sum(s.squeezed))(g.spectra());
    const before = energy();
    g.cool({ rate: (k) => 0.05 * Math.exp(-((k / 0.75) ** 6)), switched: true, most });
    g.run(20);
    assert.ok(g.control.every((v) => v === 0 || Math.abs(v) === most), "three values only");
    g.run(580);
    return energy() / before;
  };
  assert.ok(left(0.01) < 0.3, "weak light cools");
  assert.ok(left(0.2) > 1, "strong light that goes by a band of lengths and stands still between two looks heats");
  assert.throws(() => new Fluid({ n: 64 }).cool({ rate: () => 1, switched: true }), RangeError);
});
test("the camera's light heats as it must, and `kick` times as much", () => {
  const [light, blur] = [2e-4, 1.5];
  for (const kick of [1, 3]) {
    const g = new Fluid({ n: 64, dx: 1 });
    const before = g.energy();
    g.cool({ rate: () => 0, camera: { light, efficiency: 0.5, blur, atoms: 100, kick }, random: randomFrom(5) });
    g.run(2000);
    share((g.energy() - before) / g.atoms(), (kick * light * g.t) / (8 * Math.PI * blur ** 4), 0.1, `${kick}`);
  }
});
test("in a ring the flow goes round for good, and vortices between round walls run along them", () => {
  const g = new Fluid({ n: 128, box: 110 });
  const [inner, outer] = [20, 50];
  g.enclose(over(g, (x, y) => { const r = Math.hypot(x, y); return 2.5 * (2 + Math.tanh(r - outer) - Math.tanh(r - inner)); }));
  g.wind(6);
  const round = () => { // how often the phase goes round at the middle of the ring
    let turns = 0;
    let last = null;
    for (let i = 0; i <= 720; i++) {
      const [a, b] = [Math.round(35 * cos((i * Math.PI) / 360) / g.dx + 63.5), Math.round(35 * sin((i * Math.PI) / 360) / g.dx + 63.5)];
      const now = Math.atan2(g.psi.im[128 * a + b], g.psi.re[128 * a + b]);
      if (last !== null) turns += Math.atan2(sin(now - last), cos(now - last));
      last = now;
    }
    return Math.round(turns / (2 * Math.PI));
  };
  assert.equal(round(), 6);
  const flow = () => sum(g.spectra().vortical);
  const before = flow();
  g.run(800);
  assert.equal(round(), 6);
  share(flow(), before, 0.02);
  assert.equal(g.vortices().length, 0);

  const disc = new Fluid({ n: 128, box: 110 });
  const R = 50;
  disc.enclose(over(disc, (x, y) => 2.5 * (1 + Math.tanh(Math.hypot(x, y) - R))));
  disc.imprintRound([{ x: 30, y: 0, sign: 1 }], R);
  const at = () => disc.vortices()[0];
  const from = at();
  assert.equal(disc.vortices().length, 1);
  disc.run(1200);
  // Its image beyond the wall, R²/30 from the middle, carries it round at 30/(R² − 30²).
  share(Math.abs(Math.atan2(at().y, at().x) - Math.atan2(from.y, from.x)), (300 * 1) / (R * R - 900), 0.15);
  near(Math.hypot(at().x, at().y), 30, 1);
});
test("a vortex in the middle of a round wall turns there, though its image is nowhere", () => {
  for (const at of [0, 0.3, 1]) {
    const g = new Fluid({ n: 64, dx: 1, dt: 0.2 });
    g.imprintRound([{ x: at, y: 0, sign: -1 }], 25);
    const list = g.vortices();
    assert.deepEqual(list.map((v) => v.sign), [-1], `${at}`);
    assert.ok(Math.hypot(list[0].x, list[0].y) < 2);
  }
});
test("a quench leaves about as many vortices as its length says, of both signs", () => {
  const g = new Fluid({ n: 128, box: 110 });
  g.quench(5, randomFrom(1));
  const list = g.vortices();
  assert.ok(list.length > 22 && list.length < 48, `${list.length}`); // 110²/4π5² = 39 places where such a random wave is zero, of which some have met since
  near(mean(list.map((v) => v.sign)), 0, 0.2);
});
test("rubidium at 60 atoms to a square micrometre has the healing length and the speed of sound of the formulas", () => {
  const it = rubidium({ density: 60, squeeze: 4 });
  near(it.push, 0.156, 0.001);
  near(it.length, 1 / Math.sqrt(it.push * 60), 1e-12);
  near(it.speed, 2.24, 0.01);
  near(it.time, it.length / it.speed, 1e-12); // µm over mm/s is ms
  near(it.energy, it.flat * 4, 1e-9);
  share(it.atoms, 60 * it.length ** 2, 1e-12);
});
test("a grid that cannot hold the fluid, and a step that would blow up, are refused", () => {
  assert.throws(() => new Fluid({ n: 100 }), RangeError);
  assert.throws(() => new Fluid({ n: 64, box: 80 }), RangeError);
  assert.throws(() => new Fluid({ n: 64, dt: 0.4 }), RangeError);
});

// --- the demo ---------------------------------------------------------------------------------------------------------------------------
const demo = find("quantum-fluid");
const settings = (more = {}) => settle(demo, more, defaults(demo));
const small = { box: 38, vortices: 14 }; // half the side, for speed
test("a preset keeps nothing of the one before it", () => {
  const own = Object.values(demo.presets);
  const told = new Set(own.flatMap(Object.keys));
  // What only goes with one way to stir, to feed or to start is set where that way is picked.
  const idle = { paddles: (p) => p.stir !== "paddles", grating: (p) => p.form !== "lattice", speed: (p) => !["spoon", "comb", "paddles"].includes(p.stir), feedAt: (p) => !p.feed, groups: (p) => p.start !== "groups", ...Object.fromEntries(["long", "swing", "beat"].map((name) => [name, (p) => p.stir !== "lattice"])), flow: (p) => p.trap !== "ring" };
  for (const p of own) for (const name of told) assert.ok(name in p || idle[name]?.(p), `${JSON.stringify(p)} leaves out ${name}`);
  const usual = defaults(demo);
  for (const [name, v] of Object.entries(demo.presets["Clean up the sound"])) assert.equal(v, usual[name], name);
});
test("cleaning up: the sound goes and the vortices stay", () => {
  const run = new Run(demo, { ...demo.presets["Clean up the sound"], ...small, wait: 1 }, { seed: 4 });
  const before = run.readings;
  run.advance(25);
  const after = run.readings;
  assert.ok(after.sound < before.sound / 15, `${before.sound} to ${after.sound}`);
  assert.ok(after.vortices >= before.vortices - 2 && after.vortical > 0.85 * before.vortical, `${before.vortices} to ${after.vortices}`);
  const alone = new Run(demo, { ...demo.presets["Left alone"], ...small }, { seed: 4 });
  alone.advance(25);
  assert.ok(alone.readings.sound > 8 * after.sound);
  // What is left is in waves shorter than the loop acts on, so one that acts on shorter waves leaves less.
  const finer = new Run(demo, { ...demo.presets["Clean up the sound"], ...small, wait: 1, finest: 1.5 }, { seed: 4 });
  finer.advance(25);
  assert.ok(finer.readings.sound < 0.7 * after.sound && finer.readings.vortices >= before.vortices - 2, `${finer.readings.sound} and ${after.sound}`);
});
test("the hardest that the loop can be asked to cool stays cold", () => {
  const s = new Stirred(settle(demo, { healing: 0.8, finest: 1.5, rate: 600, wait: 0 }), { random: randomFrom(1) });
  const before = s.energies.sound;
  for (let i = 0; i < 5; i++) {
    s.advance(20);
    assert.ok(s.energies.sound < 0.2 * before, `${s.energies.sound} at ${s.t} ms, from ${before}`);
  }
});
test("groups of one sign hand energy up to larger scales", () => {
  for (const seed of [1, 2]) {
    const g = new Stirred(settings({ ...demo.presets["Small whirls make large ones"], box: 38, vortices: 48, groups: 4 }), { random: randomFrom(seed) });
    const low = (s) => sum([...s.vortical].filter((_, i) => i > 0 && s.k[i] < 0.055));
    g.advance(20);
    const from = g.fluid.spectra();
    const up = [];
    for (let i = 0; i < 28; i++) {
      g.advance(1.25);
      up.push(g.fluid.flux([g.scales[2]])[0].up * (g.kelvin / g.unit.time) * 1000);
    }
    const to = g.fluid.spectra();
    assert.ok(mean(up) > 0.4, `${mean(up)} nK a second`);
    assert.ok(low(to) > 1.25 * low(from), `${low(from)} to ${low(to)}`);
    assert.ok(sum([...to.vortical]) < sum([...from.vortical]), "and yet all of it together only falls");
  }
});
test("beams make vortices above a critical speed only, and a hand can hold one", () => {
  const made = (speed) => {
    const run = new Run(demo, { start: "calm", shake: 0, loop: "all", wait: 0, stir: "spoon", box: 45, speed }, { seed: 1 });
    run.advance(18);
    return run.readings.made;
  };
  assert.equal(made(0.15), 0);
  assert.ok(made(0.8) > 3);
  const run = new Run(demo, { start: "calm", shake: 0, box: 38 }, { seed: 1 });
  run.act("hold", [-0.3, 0]);
  run.advance(1.5);
  assert.equal(run.frame.beams.length, 1);
  run.act("hold", [0.3, 0]);
  run.advance(1);
  const { x } = run.frame.beams[0];
  assert.ok(x > -0.3 && x < 0.3, `on its way at ${x}`);
  run.act("hold", null);
  run.advance(2);
  assert.equal(run.frame.beams.length, 0);
});
test("the loop and the beams change in their stride, the box and the start begin anew, and a seed gives the same run however it is cut", () => {
  const run = new Run(demo, small, { seed: 5 });
  run.advance(2);
  for (const more of [{ rate: 300 }, { loop: "camera" }, { loop: "warm" }, { stir: "comb" }, { barrier: "wall" }, { feed: 100 }]) assert.equal(run.set(more), "kept", JSON.stringify(more));
  run.advance(1);
  assert.equal(run.set({ show: "density" }), "look");
  assert.equal(run.set({ start: "groups" }), "fresh");
  const [a, b] = [1, 23].map((cuts) => {
    const it = new Run(demo, { ...small, loop: "camera", stir: "paddles" }, { seed: 5 });
    for (let i = 0; i < cuts; i++) it.advance(4.6 / cuts);
    return it.readings;
  });
  assert.deepEqual(a, b);
});
test("each way to damp takes sound out, each way to drive puts energy in, and none of them shakes the walls loose", () => {
  const energy = (run) => run.readings.sound + run.readings.squeezed + run.readings.pressure + run.readings.vortical;
  const small = { box: 38, start: "calm", wait: 0 };
  const after = (more, time = 12) => {
    const run = new Run(demo, { ...small, ...more }, { seed: 3 });
    const before = energy(run);
    run.advance(time);
    return energy(run) / before;
  };
  const alone = after({ loop: "off" });
  const left = Object.fromEntries(["even", "scatter", "local", "switch"].map((form) => [form, after({ form })]));
  assert.ok(left.even < left.scatter && left.scatter < left.local && left.local < 0.75 * alone && left.switch < 0.5 * alone, JSON.stringify({ alone, ...left }));
  // A lattice acts on one length, and holds down what another one of that length drives.
  const driven = (more) => {
    const run = new Run(demo, { ...small, shake: 0, stir: "lattice", long: 9, swing: 0.03, rate: 300, ...more }, { seed: 3 });
    run.advance(12);
    return energy(run);
  };
  const [free, matched, other] = [driven({ loop: "off" }), driven({ form: "lattice", grating: 9 }), driven({ form: "lattice", grating: 14 })];
  assert.ok(matched < 0.35 * free && other > 0.7 * free, `${free}, ${matched} and ${other}`);
  // Only what is in the band goes: sound starts around 9 µm.
  assert.ok(after({ finest: 1.5, coarsest: 4 }) > 3 * after({ finest: 4, coarsest: 20 }));
  for (const stir of ["lattice", "random", "tilt"]) {
    const more = (beat) => after({ loop: "off", shake: 0.05, stir, beat }, 9);
    const [step, off] = [more(1), more(1.8)];
    assert.ok(step > 3 && (stir === "tilt" || step > 1.5 * off), `${stir}: ${step} in step and ${off} out of it`);
  }
});
test("every start has what it says, in every shape of the walls", () => {
  const at = (more) => new Stirred(settings({ box: 38, shake: 0, vortices: 20, ...more }), { random: randomFrom(6) });
  const close = (list) => mean(list.map((v) => Math.min(...list.filter((w) => w !== v && w.sign !== v.sign).map((w) => Math.hypot(v.x - w.x, v.y - w.y)))));
  for (const trap of ["box", "disc", "ring"]) {
    for (const start of ["random", "pairs", "clusters", "same", "groups", "quench"]) {
      const s = at({ trap, start, flow: 0 });
      const n = s.seen.length;
      assert.ok(start === "quench" ? n > (trap === "ring" ? 3 : 8) && n < 40 : n > (trap === "box" ? 15 : 6) && n <= 22, `${start} in a ${trap}: ${n}`);
      const turn = mean(s.seen.map((v) => v.sign));
      if (start === "same") assert.equal(turn, 1);
      else near(turn, 0, 0.3, `${start} in a ${trap}`);
      if (trap === "box" && start === "pairs") assert.ok(close(s.seen) < 9);
      if (trap === "box" && start === "clusters") assert.ok(close(s.seen) > 15);
    }
  }
  const ring = at({ trap: "ring", start: "calm", flow: 8 });
  assert.equal(ring.seen.length, 0);
  assert.ok(ring.energies.vortical > 50 * Math.max(ring.energies.sound, 1e-6), JSON.stringify(ring.energies));
  assert.ok(at({ start: "storm", box: 38 }).energies.sound > 0.5);
});
test("a mean over time smooths the spectrum and the number, axes only ever grow, and the views come when they are asked for", () => {
  const run = new Run(demo, { ...small, average: 0, evenly: 20 }, { seed: 2 });
  assert.equal(run.frame.push ?? run.frame.waves, null);
  run.advance(3);
  const [raw, most] = [run.frame.lines.sound, run.frame.most.sound];
  assert.equal(run.set({ average: 20, views: "push+waves", large: "pushk" }), "kept");
  assert.ok(run.frame.push && run.frame.waves && run.frame.pushed);
  run.advance(6);
  const rough = (list) => mean([...list].slice(1).map((v, i) => Math.abs(Math.log(v / list[i]))));
  assert.ok(rough(run.frame.lines.sound) < rough(raw));
  assert.ok(run.frame.most.sound >= most);
  const { history } = run.frame;
  const times = [...history].filter((_, i) => i % 7 === 0);
  assert.ok(times.every((t, i) => !i || t > times[i - 1]) && times.at(-1) <= run.t);
  // An axis has room for every curve, also where the fluid is at rest and only the quantum pressure is there.
  const rest = new Run(demo, { ...small, start: "calm", shake: 0, loop: "off", box: 30, healing: 0.8 }, { seed: 2 });
  assert.ok(rest.frame.most.spectrum >= Math.max(...rest.frame.lines.pressure));
  assert.equal(run.set({ spectrum: "phase" }), "kept");
  assert.equal(run.frame.lines.kinetic.length, run.frame.k.length);
  // What the loop is told to do is what the chart says it does.
  run.set({ finest: 3, coarsest: 9, feed: 0 });
  const { response, k, unit } = run.frame;
  const at = (long) => response[k.findIndex((v) => v > (2 * Math.PI * unit.length) / long)];
  assert.ok(at(5.2) > 0.85 && at(20) < 0.02 && at(1.8) < 0.02);
});
test("a press on a name shows or hides its curve, one on the end of the band moves it, and one on the fluid holds a beam", async () => {
  const { lay, hand, draw } = await import("../../../demos/parts/fluid-view.js");
  const { Recorder } = await import("../../../demos/kit/draw.js");
  const { themes } = await import("../../../demos/kit/style.js");
  const run = new Run(demo, { ...small, coarsest: 9 }, { seed: 2 });
  const said = [];
  const view = { demo, act: (...what) => said.push(what), set: (what) => (said.push(what), run.set(what)) };
  for (const [w, h] of [[1050, 740], [390, 850]]) {
    const state = () => ({ frame: run.frame, params: run.params, w, h, room: 50, head: 0, theme: themes.dark, keep, hands: true });
    const keep = {};
    draw(new Recorder(), state());
    const [name, y, from, to] = keep.legend.find(([name]) => name === "sound");
    assert.equal(hand.down({ x: (from + to) / 2, y: y - 4 }, state(), view), true);
    assert.deepEqual(said.pop(), { curves: "vortical+pressure" }, name);
    run.set({ curves: "vortical+sound+pressure" });
    const { charts: [{ at: [x, top, wide, high] }], large: [a, b, side] } = lay(state());
    const { k, unit } = run.frame;
    const place = (long) => x + (Math.log((2 * Math.PI * unit.length) / long / k[0]) / Math.log(k.at(-1) / k[0])) * wide;
    hand.down({ x: place(9) + 2, y: top + high / 2 }, state(), view);
    hand.move({ x: place(12), y: top + high / 2 }, state(), view);
    near(run.params.coarsest, 12, 0.05);
    hand.up(null, state(), view);
    run.set({ coarsest: 9 });
    said.length = 0;
    assert.equal(hand.down({ x: a + side / 2, y: b + side / 2 }, state(), view), true);
    assert.equal(said[0][0], "hold");
    near(said[0][1][0], 0, 1e-9);
    hand.up(null, state(), view);
    assert.deepEqual(said.pop(), ["hold", null]);
    assert.equal(hand.down({ x: 2, y: 2 }, state(), view), false);
  }
});
test("starts are even between the signs, apart from each other and in the box, and the grid is fine enough for every box", () => {
  for (const start of ["random", "groups"]) {
    const list = startOf({ start, vortices: 48, groups: 4 }, randomFrom(7));
    assert.equal(list.length, 48);
    assert.equal(sum(list.map((v) => v.sign)), 0);
    assert.ok(list.every((v) => Math.max(Math.abs(v.x), Math.abs(v.y)) < 0.48));
  }
  for (const groups of [2, 4, 6, 8]) {
    for (let vortices = 2; vortices <= 200; vortices += 6) {
      const list = startOf({ start: "groups", vortices, groups }, randomFrom(3));
      assert.equal(list.length, vortices, `${vortices} in ${groups} × ${groups} groups`);
      assert.equal(sum(list.map((v) => v.sign)), 0);
    }
  }
  for (let side = 36; side <= 540; side += 9) {
    const { n, dx, dt } = gridFor(side);
    assert.ok(dx <= 1.13 && dx > 0.45 && dt <= (dx * dx) / Math.PI && side / dx <= n - 18, `${side}: ${n}, ${dx}`);
  }
});

test("the library ring diagnostics can omit kinetic energy at Nyquist slopes and exact nodes", async () => {
  const qm = await import("../../../js/qmkit.js");
  const grid = qm.Grid2D.periodic({ n: 16, length: 16 });
  const gas = qm.fluid.gas({ grid });
  const samples = (f) => Float64Array.from({ length: grid.size }, (_, q) => f(Math.floor(q / 16)));
  const integrated = (psi) => {
    const parts = gas.spectra(psi);
    return Object.fromEntries(["vortical", "sound", "pressure", "squeezed"].map((key) => [key, sum(parts[key]) * parts.k[1]]));
  };
  const nyquist = samples((i) => (-1) ** i);
  near(gas.energy(nyquist), 128 * Math.PI ** 2, 1e-10);
  Object.values(integrated(nyquist)).forEach((v) => near(v, 0, 1e-10));
  // Two exact nodes: gradients there are nonzero but ψ*∇ψ/|ψ| is defined as zero at the nodes.
  const nodes = samples((i) => i === 0 || i === 8 ? 0 : Math.SQRT2 * sin(2 * Math.PI * i / 16));
  const kinetic = 2 * Math.PI ** 2;
  near(gas.energy(nodes), 64 + kinetic, 1e-10);
  const { vortical, sound, pressure, squeezed } = integrated(nodes);
  near(vortical + sound, 0, 1e-10);
  near(squeezed, 64, 1e-10);
  near(pressure, 0.75 * kinetic, 1e-10);
});
