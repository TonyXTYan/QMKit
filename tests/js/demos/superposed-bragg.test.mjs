// The tool for two Bragg resonances from one pulse: against calculated and measured curves in the two papers it follows, against sums done
// another way, and its controls.
//
//     node tests/js/demos/superposed-bragg.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { parse, run as pass, settle } from "../page.mjs";
import * as qm from "../../../js/qmkit.js";
import tool, { fringes, imprint, matrix, pulseOf, scales, solve, Superposed, waveform, windows } from "../../../demos/superposed-bragg.js";
import { defaults, settle as settings } from "../../../demos/kit/define.js";
import { run } from "../../../demos/index.js";

const near = (a, b, by, what = "") => assert.ok(Math.abs(a - b) <= by, `${what} ${a}, not ${b}`);
const { PI } = Math;
const P = (given = {}) => settings(tool, given);

test("single pulses, against the calculated curves in figures 2 and 3 of arXiv:2411.09284", () => {
  // [detuning in kHz, share], taken from the drawing. The curves are means over 1 kHz, as the paper says. Where one is steep, by its slope,
  // a hundredth of a kHz in the drawing is a hundredth of a share.
  const curves = [
    [{ shape: "square", duration: 133, rabi: 1.88 }, 0.004, [[-10.67, 0.028], [-7.65, 0.002], [-4.23, 0.144], [-1.61, 0.422], [0, 0.495], [1.41, 0.438], [3.02, 0.274], [6.04, 0.021], [10.27, 0.028]]],
    [{ shape: "sinc", duration: 1000, zeros: 3.76, rabi: 1.88 }, 0.006, [[-4.43, 0.008], [-2.82, 0.461], [-2.01, 0.461], [-1.21, 0.498], [0.2, 0.487], [1.01, 0.509], [1.81, 0.458], [2.62, 0.485], [4.83, 0.007]]],
    [{ shape: "square", duration: 266, rabi: 1.88 }, 0.005, [[-4.83, 0.107], [-3.42, 0.012], [-2.21, 0.191], [-1.41, 0.544], [-0.6, 0.881], [0, 0.974], [2.82, 0.042], [5.03, 0.11]]],
    [{ shape: "sinc", duration: 1500, zeros: 3.075, rabi: 2.05 }, 0.03, [[-3.19, 0.011], [-1.98, 0.115], [-1.18, 0.718], [-0.57, 0.935], [0.03, 0.961], [0.63, 0.935], [2.65, 0.076], [4.66, 0]]],
    [{ shape: "reburp", duration: 1e3 / (2 * 0.48 * 0.57), rabi: 6.24 * 0.57 }, 0.012, [[-4.43, 0.002], [-2.82, 0.009], [-1.61, 0.368], [-0.8, 0.972], [0.6, 0.993], [1.21, 0.75], [2.01, 0.08], [3.22, 0.005]]],
  ];
  for (const [given, by, points] of curves) {
    const p = P({ ...given, angle: 31, separation: 0, modulation: 0 });
    const pulse = pulseOf(p);
    for (const [kHz, share] of points) {
      const all = Array.from({ length: 11 }, (_, i) => pulse.transfer(((kHz + (i - 5) / 10) * scales(p).perKHz) / 4));
      near((all.reduce((a, b) => a + b) - (all[0] + all[10]) / 2) / 10, share, by, `${given.shape} ${given.duration} µs at ${kHz} kHz:`);
    }
  }
  // "All points in the interval [−0.5 kHz, 0.5 kHz] are better than 98%", for the reburp pulse.
  const p = P({ ...curves[4][0], angle: 31, separation: 0, modulation: 0 });
  for (const kHz of [-0.5, -0.25, 0, 0.25, 0.5]) assert.ok(pulseOf(p).transfer((kHz * scales(p).perKHz) / 4) > 0.98);
});

test("two resonances where arXiv:2609.02009 has them: 21 kHz is ±16 mm/s, drawn in a little by each other's light", () => {
  const p = P({ modulation: 0 });
  near(scales(p).shift * scales(p).speed, 16.08, 0.01);
  // The pulse of 75.2 µs, read as four σ: the fitted curves in figure 2(a) have full widths of 9.8 and 10.9 mm/s, peaks at 14.0 and −15.0
  // mm/s, and 0.04 between them. One frequency alone has 9.5.
  const { readings, frame } = run(tool, p);
  near(readings.widthA, 10.4, 0.6);
  assert.ok(readings.peakA < 15.6 && readings.peakA > 14.5);
  near(readings.peakB, -readings.peakA, 0.02);
  near(frame.live.length, frame.speeds.length, 0);
  const middle = frame.speeds.reduce((m, v, i) => (Math.abs(v) < Math.abs(frame.speeds[m]) ? i : m), 0);
  near(frame.profile[middle], 0.04, 0.03);
  // Read as the full width at half maximum, the resonances have a σ of 2.5 mm/s, the width that the text gives.
  const long = P({ duration: 75.2, modulation: 0 });
  near(run(tool, { ...long, rabi: solve(long) }).readings.widthA / 2.355, 2.55, 0.1);
});

test("the distance between the resonances follows the modulation, with a slope of 1.02(4) in arXiv:2411.09284", () => {
  const found = [5, 7, 9].map((separation) => {
    const p = P({ shape: "sinc", angle: 31, duration: 1500, zeros: 3.075, rabi: 1.5, separation, modulation: 0, window: 0 });
    // The middle of what is turned over by more than half of the most, on A's side.
    const q = Array.from({ length: 121 }, (_, i) => scales(p).shift * (0.6 + (0.8 * i) / 120));
    const v = q.map((x) => pulseOf(p).transfer(x));
    const high = q.filter((_, i) => v[i] > Math.max(...v) / 2);
    return (4 * (high[0] + high.at(-1))) / 2 / scales(p).perKHz;
  });
  near((found[2] - found[0]) / 4, 1, 0.03);
  near(found[2], 9, 0.1);
});

test("φ_m turns the phases of A and B in opposite directions, and φ₀ both together", () => {
  for (const given of [{}, { rabi: 12 }, { shape: "sinc", angle: 31, duration: 1000, zeros: 3.76, rabi: 3.8, separation: 5, window: 6 }]) {
    for (const [phase, modulation] of [[0, 0], [0, 0.5], [0.3, -0.8], [-0.9, 0.35]]) {
      const { phaseA, phaseB, spreadA } = run(tool, P({ ...given, phase, modulation })).readings;
      near(phaseA, PI * (phase + modulation), 0.03, "A");
      near(phaseB, PI * (phase - modulation), 0.03, "B");
      assert.ok(spreadA < 0.03);
    }
  }
  // Light that reads the same backwards gives every velocity one phase, however close the resonances.
  const p = P({ separation: 6, modulation: 0, phase: 0.2 });
  for (const q of [-0.2, 0, 0.05, 0.15]) near(imprint(matrix(p, q), 0.2 * PI), 0.2 * PI, 1e-4);
  // Too close and with a phase, they are pulled.
  assert.ok(Math.abs(run(tool, { ...p, separation: 9, modulation: 0.25, window: 5 }).readings.phaseA - 0.45 * PI) > 0.1);
});

test("a pulse's four amplitudes are those of a unitary, and atoms that start above are the same light in a mirror", () => {
  const p = P({ rabi: 13, modulation: 0.3, balance: 0.4, phase: 0.1 });
  for (const q of [0.2, -0.31]) {
    const m = matrix(p, q);
    const size = ([a, b]) => a * a + b * b;
    near(size(m.ll) + size(m.ul), 1, 1e-4);
    near(size(m.uu) + size(m.lu), 1, 1e-4);
    near(m.ll[0] * m.lu[0] + m.ll[1] * m.lu[1] + m.ul[0] * m.uu[0] + m.ul[1] * m.uu[1], 0, 2e-3);
    near(m.ll[1] * m.lu[0] - m.ll[0] * m.lu[1] + m.ul[1] * m.uu[0] - m.ul[0] * m.uu[1], 0, 2e-3);
  }
});

test("the mean over a window counts every resonance that is inside it, and phases that differ by π are one", () => {
  // A and B are each in the other's window here, and both far narrower than it.
  const p = P({ duration: 1000, rabi: 0.9, separation: 3, window: 20, modulation: 0 });
  const { shift, half } = scales(p);
  const n = 1200;
  let mean = 0;
  for (let i = 0; i <= n; i++) mean += (pulseOf(p).transfer(shift + half * ((2 * i) / n - 1)) * (i === 0 || i === n ? 1 : i % 2 ? 4 : 2)) / 3 / n;
  const got = run(tool, p).readings;
  near(got.transferredA, mean, 1e-4);
  near(got.transferredB, mean, 1e-4);
  // Light so strong that its ripples fill the window.
  const strong = P({ shape: "square", duration: 2000, rabi: 30, window: 20 });
  near(windows(strong).weights.reduce((sum, w) => sum + w, 0), 1, 1e-12);
  near(run(tool, strong).readings.transferredA, 0.40666, 1e-3); // Simpson's rule with 1,200 and with 2,400 steps
  // One tone gives every velocity the same phase, π/2 from what was asked of B, where rounding alone says to which side.
  for (const modulation of [0.2499, 0.25, 0.2501]) {
    const { phaseB, spreadB } = run(tool, P({ separation: 0, balance: 1, modulation, rabi: 10 })).readings;
    near(Math.sin(phaseB - Math.PI * modulation), 0, 1e-9);
    near(spreadB, 0, 1e-9);
  }
});

test("long and strong pulses are followed in steps short enough", () => {
  for (const given of [
    { shape: "square", duration: 1200, rabi: 350, separation: 17, balance: 0.8, modulation: -0.55 },
    { shape: "gaussian", duration: 1000, rabi: 40, separation: 60 },
    { shape: "sinc", duration: 900, rabi: 60, separation: 30, balance: 0.4 },
    { shape: "sine", duration: 300, rabi: 200, separation: 5 },
    { shape: "reburp", duration: 600, rabi: 400, separation: 44, atom: "he3" },
  ]) {
    const p = P(given);
    const { shift } = scales(p);
    const [it, fine] = [pulseOf(p), pulseOf(p, { good: 2e-6 })].map((pulse) => pulse.amplitudes(shift));
    it.re.forEach((v, i) => near(Math.hypot(v - fine.re[i], it.im[i] - fine.im[i]), 0, 1e-3, given.shape));
  }
});

test("the curve through the pulse is where the atoms are at the moment that is marked, however often they go to and fro", () => {
  for (const given of [{ shape: "square", duration: 2000, rabi: 100, separation: 0, modulation: 0, window: 0 }, { duration: 100, rabi: 60, separation: 40, window: 0 }]) {
    const it = new Superposed(P(given));
    const middle = it.speeds.length >> 1;
    for (const part of [0.31, 0.5, 0.7395833]) {
      it.seek(part * it.end);
      const { live, seen } = it.frame();
      near(seen, part * it.end, it.end / 700); // the line on the light is drawn there
      const { rows, orders } = it.pulse.trace([it.span * ((2 * seen) / it.end - 1)], it.speeds[middle] / it.s.speed);
      near(live[middle], rows[0][orders.indexOf(1)], 0.03);
    }
  }
});

test("with no light there is no resonance to measure, and a window made narrow in the middle of a drag does no harm", () => {
  const { peaks } = new Superposed(P({ separation: 0, balance: 1, rabi: 0.05, duration: 5 }));
  assert.ok(peaks.every(({ width }) => width === null || Number.isFinite(width)));
  const dark = new Superposed({ ...P(), rabi: 0 });
  assert.ok(dark.peaks.every(({ width }) => width === null));
  const [frame, keep] = [dark.frame(), {}];
  const { down, move } = tool.pictures.stage.hand;
  const set = [];
  for (let x = 0; x < 900 && keep.held !== "dial"; x += 20) for (let y = 0; y < 600 && keep.held !== "dial"; y += 20) down({ x, y }, { frame, w: 1000, h: 600, room: 0, keep }, { set: (v) => set.push(v) });
  assert.equal(keep.held, "dial");
  assert.equal(move({ x: 50, y: 50 }, { frame, w: 300, h: 600, room: 0, keep }, { set: () => assert.fail() }), false);
});

test("the animation starts with every atom below and ends where the readings say, however strong a Gaussian is", () => {
  for (const given of [{}, { duration: 400, rabi: 500, separation: 0, modulation: 0, window: 0 }, { duration: 60, rabi: 90, window: 0 }]) {
    const it = new Superposed(P(given));
    assert.ok(Math.max(...it.frame().live) < 5e-4);
    it.seek(it.end);
    const { live, profile } = it.frame();
    live.forEach((v, i) => near(v, profile[i], 0.02));
    near(tool.still(P(given)), it.end, 1e-6 * it.end);
  }
});

test("the line drawn against velocity is where the atoms go, between the points too, and ripples too many to draw are owned up to", () => {
  for (const [given, by] of [[{}, 0.02], [{ shape: "square", duration: 1000, rabi: 10, window: 0 }, 0.1], [{ shape: "square", duration: 300, rabi: 100, window: 0 }, 0.05]]) {
    const { speeds, profile, pulse, s, fine } = new Superposed(P(given));
    assert.ok(fine);
    for (let i = 3; i < speeds.length; i += 7) near((profile[i] + profile[i - 1]) / 2, pulse.transfer((speeds[i] + speeds[i - 1]) / 2 / s.speed), by);
  }
  assert.ok(!new Superposed(P({ shape: "square", duration: 1200, rabi: 350, separation: 17, window: 0 })).fine);
  // And at the moments within the pulse, where it may ripple more than at the end.
  const { speeds, grown, pulse, s, span, within } = new Superposed(P({ shape: "square", duration: 700, rabi: 30, window: 0 }));
  assert.ok(within);
  const last = grown[0].length - 2;
  const i = Math.round(0.67 * last);
  for (let k = 1; k < speeds.length; k++) {
    const { orders, rows } = pulse.trace([span * ((2 * i) / last - 1)], (speeds[k] + speeds[k - 1]) / 2 / s.speed);
    near((grown[k][i] + grown[k - 1][i]) / 2, rows[0][orders.indexOf(1)], 0.03);
  }
});

test("the light is drawn and saved with every cycle in it, or as the band that it fills", () => {
  const turns = (list) => list.filter((v, i) => i && v * list[i - 1] < 0).length / 2;
  const some = new Superposed(P({ duration: 400, separation: 50 }));
  assert.equal(some.band, false);
  near(turns(some.wave), 50e-3 * some.end, 1);
  const many = new Superposed(P({ shape: "sine", duration: 600, separation: 100, window: 0 }));
  assert.equal(many.band, true);
  const saved = waveform(P({ duration: 2000, separation: 100 })).trim().split("\n").slice(1).map((row) => +row.split(",")[3]);
  near(turns(saved), 100e-3 * (10 / 2.35482) * 2000, 2);
});

test("Bell fringes: the swing of E(φ_A, φ_B) summed port by port, as φ₀ goes round", () => {
  // The last one is so strong that it throws many atoms out of the four ports.
  for (const given of [{ rabi: 12.05, window: 4 }, { rabi: 9, separation: 12, window: 4, modulation: 0.2 }, { shape: "square", duration: 5, rabi: 500, window: 0 }]) {
    const p = P(given);
    const steps = 48;
    const E = Array.from({ length: steps }, (_, i) => {
      const w = windows(p);
      const [a, b] = [w.a, w.b].map((list) => list.map((q) => matrix({ ...p, phase: i / steps }, q)));
      let [sum, all] = [0, 0];
      a.forEach((m, j) => {
        const n = b[j];
        const weight = w.weights[j];
        for (const [x, s] of [["l", 1], ["u", -1]]) {
          for (const [y, t] of [["l", 1], ["u", -1]]) {
            // Both atoms from below, or both from above. The free phases of the two together are the same for each.
            const [c, d, e, f] = [m[x + "l"], n[y + "l"], m[x + "u"], n[y + "u"]];
            const [re, im] = [c[0] * d[0] - c[1] * d[1] + e[0] * f[0] - e[1] * f[1], c[0] * d[1] + c[1] * d[0] + e[0] * f[1] + e[1] * f[0]];
            sum += (s * t * weight * (re * re + im * im)) / 2;
            all += (weight * (re * re + im * im)) / 2;
          }
        }
      });
      return sum / all;
    });
    near(run(tool, p).readings.visibility, (Math.max(...E) - Math.min(...E)) / 2, 4e-3, JSON.stringify(given));
  }
  // A perfect splitter leaves all of it, and a mirror none.
  const at = (theta) => ({ ll: [Math.cos(theta), 0], ul: [0, -Math.sin(theta)], uu: [Math.cos(theta), 0], lu: [0, -Math.sin(theta)] });
  near(fringes([at(PI / 4)], [at(PI / 4)]), 1, 1e-12);
  near(fringes([at(PI / 2)], [at(PI / 2)]), 0, 1e-12);
});

test("Mirror and Beam splitter find what they say, and a cosine needs twice the light of one resonance", () => {
  for (const given of [{}, { shape: "sinc", angle: 31, duration: 1000, zeros: 3.76, separation: 5, window: 6 }, { atom: "he3", balance: 0.3, separation: 30 }]) {
    const p = P(given);
    const side = p.balance < 0.5 ? "B" : "A";
    const share = (rabi) => run(tool, { ...p, rabi }).readings[`transferred${side}`];
    const mirror = solve(p);
    assert.ok(share(mirror) >= Math.max(share(0.96 * mirror), share(1.04 * mirror)) - 1e-3, JSON.stringify(given));
    near(share(solve(p, "splitter")), 0.5, 0.02, JSON.stringify(given));
  }
  // Atoms that no such pulse can reach do not count, only those near the middle of the resonance.
  for (const given of [{ duration: 200, window: 20 }, { shape: "square", duration: 1000, window: 20 }]) {
    const p = P(given);
    const middle = (goal) => run(tool, { ...p, window: 0.1, rabi: solve(p, goal) }).readings.transferredA;
    assert.ok(middle("mirror") > 0.97 && middle("splitter") > 0.5 && middle("splitter") < 0.8, JSON.stringify(given));
  }
  const p = P({ window: 0, separation: 40 });
  near(solve(p) / solve(P({ window: 0, separation: 0, modulation: 0 })), 2, 0.03);
  // Two tones on one velocity that nearly cancel take far more.
  const against = P({ window: 0, separation: 0, modulation: 0.45 });
  assert.ok(run(tool, { ...against, rabi: solve(against) }).readings.transferredA > 0.99);
  near(run(tool, { ...against, rabi: solve(against, "splitter") }).readings.transferredA, 0.5, 0.01);
});

test("the mean over a window finds a resonance much narrower than it", () => {
  for (const given of [{ duration: 1000, rabi: 0.93 }, { shape: "sinc", angle: 60, duration: 1500, zeros: 4, rabi: 4, window: 20 }, { window: 3 }, {}]) {
    const p = P(given);
    const { weights, a } = windows(p);
    near(weights.reduce((x, y) => x + y), 1, 1e-12);
    const { half, shift } = scales(p);
    const n = 1500;
    const pulse = pulseOf(p);
    let sum = 0;
    for (let i = 0; i < n; i++) sum += pulse.transfer(shift + half * ((2 * (i + 0.5)) / n - 1)) / n;
    near(run(tool, p).readings.transferredA, sum, 4e-3, JSON.stringify(given));
    assert.ok(a.length < 120);
  }
});

test("the frame: the curve ends as it says, the map agrees with it, and with no light of its own a side does nothing", () => {
  for (const given of [{}, { separation: 9, balance: 0.3 }, { ...tool.presets["Sinc splitter"] }, { separation: 0, modulation: 0, rabi: 10 }]) {
    const it = run(tool, given);
    it.seek(it.end);
    const { frame: f, params: p } = it;
    f.live.forEach((v, i) => near(v, f.profile[i], 0.02));
    const { map } = f;
    const row = Math.min(Math.floor((p.separation / map.most) * map.rows), map.rows - 1);
    const line = Array.from({ length: map.columns }, (_, i) => map.data[row * map.columns + i]);
    // One row stands for a stretch of ω_m, so what is compared is how many atoms are turned over in all.
    const all = f.speeds.slice(1).reduce((sum, v, i) => sum + ((f.profile[i] + f.profile[i + 1]) / 2) * (v - f.speeds[i]), 0);
    near((line.reduce((a, b) => a + b, 0) * 2 * map.reach) / map.columns / all, 1, 0.08, JSON.stringify(given));
    assert.ok(map.data.every((v) => v >= -1e-6 && v <= 1.001));
  }
  // Where one tone is resonant with the next momentum up from the other's atoms, the map has that too.
  const { map } = run(tool, { separation: 87.5 }).frame;
  const [row, p] = [Math.floor((87.5 / map.most) * map.rows), P()];
  const one = { ...p, separation: (map.most * (row + 0.5)) / map.rows };
  const line = Array.from({ length: map.columns }, (_, i) => map.data[row * map.columns + i]);
  const middle = scales(one).shift * scales(one).speed;
  const pixel = Math.floor(((middle + map.reach) / (2 * map.reach)) * map.columns);
  const at = (i) => -map.reach + ((i + 0.5) * 2 * map.reach) / map.columns;
  near(line[pixel], pulseOf(one).transfer(at(pixel) / scales(one).speed), 0.12);
  assert.ok(line[pixel] < 0.8);
  const { sides: [a, b] } = run(tool, { balance: 1, separation: 40, rabi: 10 }).frame;
  assert.ok(a.go > 0.5 && b.go < 1e-3 && a.wrong < 1e-6);
});

test("the map between two resonances far apart holds what is there, not a line from one to the other", () => {
  const p = P({ shape: "square", duration: 1000, rabi: 1, window: 0 });
  const { map } = new Superposed(p);
  const row = Math.round((p.separation / map.most) * map.rows - 0.5);
  const separation = (map.most * (row + 0.5)) / map.rows;
  const [wide, pulse] = [(2 * map.reach) / map.columns / scales(p).speed, pulseOf({ ...p, separation })];
  for (const column of [45, 47, 40]) {
    let mean = 0;
    for (let i = 0; i < 400; i++) mean += pulse.transfer(wide * (column - 45 + (i + 0.5) / 400)) / 400;
    near(map.data[row * map.columns + column], mean, 1e-3);
  }
});

test("the saved waveform is the light: its cosine, its size and its steps of π", () => {
  const p = P({ shape: "sinc", angle: 31, duration: 1000, zeros: 3, rabi: 4, separation: 5, modulation: 0.25, phase: 0.1 });
  const [head, ...rows] = waveform(p, { samples: 401 }).trim().split("\n");
  assert.equal(head, "time_us,rabi_kHz,phase_rad,along_phi0_kHz");
  assert.equal(rows.length, 401);
  for (const row of rows) {
    const [t, size, phase, along] = row.split(",").map(Number);
    const x = (2 * PI * 3 * (t - 500)) / 1000;
    near(along, 4 * (x ? Math.sin(x) / x : 1) * Math.cos((2 * PI * 5 * (t - 500)) / 1000 + PI / 4), 1e-5);
    near(size * Math.cos(phase - 0.1 * PI), along, 1e-5);
    near(size, Math.abs(along), 1e-5);
  }
  const g = waveform(P({ balance: 0.3 }), { samples: 11 }).trim().split("\n").slice(1).map((row) => row.split(",").map(Number));
  near(g[0][0], 0, 1e-9);
  near(g.at(-1)[0], (10 * P().duration) / (2 * Math.sqrt(2 * Math.LN2)), 1e-3); // to five σ on either side, as far as the pulse is followed
});

test("the library's two tones are a separate integration's two tones", () => {
  // Fourth-order Runge-Kutta in the frame of the free phases, with five states.
  const [rabi, width, rate, phi, q] = [1.1, 1.8, 1, 0.6, 0.23];
  const m = [-5, -3, -1, 1, 3, 5];
  const slope = (t, y) => {
    const light = (rabi / 2) * Math.exp((-t * t) / (2 * width * width)) * Math.cos(rate * t + phi);
    return m.flatMap((v, i) => {
      let [re, im] = [0, 0];
      for (const j of [i - 1, i + 1]) {
        if (!m[j] && m[j] !== 0) continue;
        const turn = ((v + q) ** 2 - (m[j] + q) ** 2) * t;
        const [c, s] = [light * Math.cos(turn), light * Math.sin(turn)];
        re += c * y[2 * j + 1] + s * y[2 * j];
        im -= c * y[2 * j] - s * y[2 * j + 1];
      }
      return [re, im];
    });
  };
  let y = m.flatMap((v) => [v === -1 ? 1 : 0, 0]);
  const [n, end] = [6000, 5 * width];
  const h = (2 * end) / n;
  const add = (a, b, f) => a.map((v, i) => v + f * b[i]);
  for (let i = 0; i < n; i++) {
    const t = -end + i * h;
    const k1 = slope(t, y);
    const k2 = slope(t + h / 2, add(y, k1, h / 2));
    const k3 = slope(t + h / 2, add(y, k2, h / 2));
    const k4 = slope(t + h, add(y, k3, h));
    y = y.map((v, j) => v + (h / 6) * (k1[j] + 2 * k2[j] + 2 * k3[j] + k4[j]));
  }
  const pulse = qm.bragg.pulse({ order: 1, rabi, width, step: 0.02, tones: [[0.5, rate, phi], [0.5, -rate, -phi]] });
  near(pulse.transfer(q), y[6] ** 2 + y[7] ** 2, 1e-7);
});

// --- its controls ---------------------------------------------------------------------------------------------------------------------
const { place } = await import("../../../demos/page.js");
parse('<body><section class="demo"></section></body>');
const section = document.querySelector(".demo");
const view = place(tool, section);
settle([section]);

test("the page: what a shape needs shows, buttons find the light, and a press on the map takes ω_m from there", async () => {
  await pass(3);
  await view.settled();
  const row = (name) => section.querySelector(`[data-param="${name}"]`).parentElement;
  assert.equal(row("zeros").hidden, true);
  view.set({ shape: "sinc", angle: 31, duration: 1000, separation: 5 });
  await view.settled();
  assert.equal(row("zeros").hidden, false);
  assert.match(row("duration").textContent, /from start to end/);
  const press = async (text) => {
    section.querySelectorAll("button").find((e) => e.textContent === text).click();
    await view.settled();
  };
  view.set({ ...defaults(tool) });
  await press("Beam splitter");
  near(view.readings.transferredA, 0.5, 0.01);
  await press("Mirror");
  assert.ok(view.readings.transferredA > 0.75);
  assert.ok(section.querySelectorAll("button").some((e) => /waveform/.test(e.textContent)));
  // A press, on a stage of an ordinary size.
  const { hand } = tool.pictures.stage;
  for (const [w, h] of [[1100, 640], [380, 720]]) {
    const state = { frame: view.shown.frame, params: view.params, w, h, room: 50, keep: {} };
    let got = {};
    const catcher = { set: (it) => (got = it) };
    assert.notEqual(hand.down({ x: 0.75 * w, y: 0.75 * h - 20 }, state, catcher), false);
    assert.ok(got.separation > 0 && got.separation < state.frame.map.most, JSON.stringify(got));
    hand.move({ x: 0.75 * w, y: 0 }, state, catcher);
    assert.equal(got.separation, state.frame.map.most);
    assert.equal(hand.down({ x: 2, y: 2 }, { ...state, keep: {} }, catcher), false);
    if (w < 600) continue;
    hand.down({ x: 0.25 * w, y: 0.7 * h }, { ...state, keep: {} }, catcher);
    assert.ok(Math.abs(got.modulation) < 1);
  }
  const canvas = section.querySelector("canvas");
  const before = view.params;
  canvas.fire("keydown", { key: "ArrowUp" });
  canvas.fire("keydown", { key: "ArrowRight" });
  await view.settled();
  near(view.params.separation, before.separation + 0.5, 1e-9);
  near(view.params.modulation, before.modulation + 0.02, 1e-9);
  view.destroy();
});
