// Draws the figures in docs/figures/ from QMKit itself. Run it again if a page's numbers change, and look at what it drew:
//
//     node tools/docs/figures.mjs
//
// They are files in the repository so that they show on GitHub too. Greys only, as on the site, and every line is named where it ends.

import { writeFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import * as qm from "../../js/qmkit.js";
import { DEFAULT, themes } from "../../demos/kit/style.js";

const { ink: INK, soft: SOFT, line: LINE, panel: PANEL } = themes[DEFAULT];
const safe = (s) => String(s).replace(/&/g, "&amp;").replace(/</g, "&lt;");
const n1 = (v) => String(Math.round(v * 10) / 10);

/** One set of axes. `x` and `y` are `{ from, to, log, ticks: [[value, words], …], words }`. */
function plot({ w = 760, h = 340, box = [70, 44, 24, 52], x, y, lines, notes = [], under = "" }) {
  const [left, top, right, bottom] = box;
  const scale = ({ from, to, log }, a, b) => (log
    ? (v) => a + ((b - a) * Math.log(v / from)) / Math.log(to / from)
    : (v) => a + ((b - a) * (v - from)) / (to - from));
  const [X, Y] = [scale(x, left, w - right), scale(y, h - bottom, top)];
  const text = (at, up, words, { anchor = "start", fill = SOFT } = {}) => `<text x="${n1(at)}" y="${n1(up)}" text-anchor="${anchor}" fill="${fill}">${safe(words)}</text>`;
  const parts = [
    under,
    ...y.ticks.map(([v, words]) => `<path d="M${left} ${n1(Y(v))}H${w - right}" stroke="${LINE}"/>${text(left - 10, Y(v) + 5, words, { anchor: "end" })}`),
    ...x.ticks.map(([v, words]) => text(X(v), h - bottom + 22, words, { anchor: "middle" })),
    text((left + w - right) / 2, h - 8, x.words, { anchor: "middle" }),
    y.words ? text(left, 24, y.words) : "",
    ...lines.map(({ points, dash = "", stroke = INK, dots, fill }) => {
      const at = points.map(([a, b]) => `${n1(X(a))} ${n1(Y(b))}`);
      return `${fill ? `<path d="M${at.join("L")}Z" fill="${fill}"/>` : `<path d="M${at.join("L")}" fill="none" stroke="${stroke}" stroke-width="2" stroke-linejoin="round" stroke-dasharray="${dash}"/>`}${dots ? points.map(([a, b]) => `<circle cx="${n1(X(a))}" cy="${n1(Y(b))}" r="4.5" fill="${stroke}"/>`).join("") : ""}`;
    }),
    ...notes.map(([a, b, words, more]) => text(X(a) + (more?.dx ?? 0), Y(b) + (more?.dy ?? 0), words, { fill: INK, ...more })),
  ];
  return `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${w} ${h}" font-family="-apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif" font-size="14">
<rect width="${w}" height="${h}" rx="6" fill="${PANEL}"/>
${parts.filter(Boolean).join("\n")}
</svg>
`;
}
const save = (name, svg) => writeFileSync(fileURLToPath(new URL(`../../docs/figures/${name}.svg`, import.meta.url)), svg);
const density = (psi) => psi.re.map((re, i) => re * re + psi.im[i] ** 2);

// --- a packet and a barrier, at three times -----------------------------------------------------------------------------------
{
  const grid = qm.Grid.periodic({ n: 1024, length: 80 });
  const packet = qm.packets.freeGaussian({ sigma0: 1, x0: -15, k0: 3 });
  const evolve = qm.evolve1d.splitStep({ grid, V: grid.coverage(0, 0.5).map((c) => 6 * c), dt: 0.005 });
  const [w, h, row] = [760, 390, 110];
  let psi = packet.psi(grid.x);
  const X = (x) => 70 + ((x + 24) / 48) * 666;
  const parts = [];
  [[0, "t = 0"], [1000, "t = 5"], [1000, "t = 10"]].forEach(([steps, words], i) => {
    if (steps) psi = evolve.step(psi, steps);
    const base = 20 + row * (i + 1);
    const d = density(psi);
    const at = [...grid.x].flatMap((x, j) => (Math.abs(x) <= 24 ? [`${n1(X(x))} ${n1(base - 200 * d[j])}`] : []));
    parts.push(`<rect x="${n1(X(0))}" y="${base - 90}" width="${n1(X(0.5) - X(0))}" height="90" fill="${LINE}"/>`,
      `<path d="M70 ${base}H736" stroke="${LINE}"/>`, `<path d="M${at.join("L")}" fill="none" stroke="${INK}" stroke-width="2" stroke-linejoin="round"/>`,
      `<text x="60" y="${base - 2}" text-anchor="end" fill="${SOFT}">${words}</text>`);
    if (i === 2) {
      const through = grid.integrate(d.map((v, j) => (grid.x[j] > 0.5 ? v : 0)));
      parts.push(`<text x="${n1(X(-19))}" y="${base - 60}" fill="${INK}">${(1 - through).toFixed(2)} back</text>`,
        `<text x="${n1(X(13))}" y="${base - 60}" fill="${INK}">${through.toFixed(2)} through</text>`);
    }
  });
  for (const x of [-20, -10, 0, 10, 20]) parts.push(`<text x="${n1(X(x))}" y="${20 + 3 * row + 20}" text-anchor="middle" fill="${SOFT}">${String(x).replace("-", "−")}</text>`);
  parts.push(`<text x="${n1(X(24))}" y="${20 + 3 * row + 20}" text-anchor="end" fill="${SOFT}">x</text>`);
  save("packet", `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${w} ${h}" font-family="-apple-system, 'Segoe UI', Roboto, Helvetica, Arial, sans-serif" font-size="14">
<rect width="${w}" height="${h}" rx="6" fill="${PANEL}"/>
${parts.join("\n")}
</svg>
`);
}

// --- what a sharp wall costs on a coarse grid ------------------------------------------------------------------------------------
{
  const packet = qm.packets.freeGaussian({ sigma0: 1, x0: -15, k0: 3 });
  const through = (n, wall, dt = 0.005) => {
    const grid = qm.Grid.periodic({ n, length: 80 });
    const d = density(qm.evolve1d.splitStep({ grid, V: wall(grid).map((v) => 6 * v), dt }).step(packet.psi(grid.x), Math.round(10 / dt)));
    return grid.integrate(d.map((v, i) => (grid.x[i] > 0.5 ? v : 0)));
  };
  const covered = (grid) => grid.coverage(0, 0.5);
  const plain = (grid) => grid.x.map((x) => (x >= 0 && x <= 0.5 ? 1 : 0));
  const exact = through(8192, covered, 0.0025);
  const curve = (wall) => [256, 512, 1024, 2048].map((n) => [80 / n, Math.abs(through(n, wall) - exact)]);
  const [a, b] = [curve(plain), curve(covered)];
  console.log("coverage", exact, a, b);
  save("coverage", plot({
    x: { from: 0.034, to: 0.36, log: true, ticks: [[0.0390625, "0.04"], [0.078125, "0.08"], [0.15625, "0.16"], [0.3125, "0.31"]], words: "spacing dx" },
    y: { from: 1e-4, to: 0.3, log: true, ticks: [[1e-4, "0.0001"], [1e-3, "0.001"], [1e-2, "0.01"], [1e-1, "0.1"]], words: "error of the share that gets through" },
    lines: [{ points: a, dash: "6 5", dots: true, stroke: SOFT }, { points: b, dots: true }],
    notes: [[0.11, a[2][1], "a plain wall", { dy: 4, dx: -10 }], [0.11, b[2][1], "coverage", { dy: 6, dx: 6 }]],
  }));
}

// --- fringes behind two slits ------------------------------------------------------------------------------------------------------
{
  const grid = qm.Grid2D.periodic({ n: 256, length: 40 });
  const [low, high] = [grid.gy.coverage(-2.5, -1.5), grid.gy.coverage(1.5, 2.5)];
  const V = grid.product(grid.gx.coverage(-0.5, 0.5), low.map((v, j) => 60 * (1 - v - high[j])));
  const start = grid.product(qm.packets.freeGaussian({ sigma0: 2, x0: -8, k0: 5 }).psi(grid.x), qm.packets.freeGaussian({ sigma0: 3 }).psi(grid.y));
  const hits = new Float64Array(grid.size);
  qm.evolve2d.splitStep({ grid, V, dt: 0.005, mask: qm.evolve2d.absorbingMask({ grid, width: [5, 3] }) }).step(start, 1200, hits);
  const along = [...grid.y].map((_, j) => grid.dx * grid.x.reduce((s, x, i) => (x > 10 ? s + hits[i * grid.ny + j] : s), 0));
  let [mean, sum] = [0, 0];
  grid.x.forEach((x, i) => { if (x > 10) for (let j = 0; j < grid.ny; j++) if (Math.abs(grid.y[j]) < 8) { mean += x * hits[i * grid.ny + j]; sum += hits[i * grid.ny + j]; } });
  console.log("fringes: absorbed on average at x =", mean / sum);
  const [step, top] = [grid.dy, Math.max(...along)];
  save("fringes", plot({
    h: 280,
    x: { from: -16, to: 16, ticks: [-15, -10, -5, 0, 5, 10, 15].map((v) => [v, String(v).replace("-", "−")]), words: "y along the screen" },
    y: { from: 0, to: top * 1.05, ticks: [[0, "0"]], words: "clicks" },
    lines: [{ points: [...grid.y].map((y, j) => [y, along[j]]).filter(([y]) => Math.abs(y) <= 16 + step) .filter(([y]) => Math.abs(y) <= 16) }],
  }));
}

// --- two barriers ----------------------------------------------------------------------------------------------------------------------
{
  const two = qm.scatter.piecewise({ edges: [0, 0.5, 2.5, 3], V: [0, 6, 0, 6, 0] });
  const one = qm.scatter.barrier({ V0: 6, a: 0.5 });
  const E = Array.from({ length: 1180 }, (_, i) => 0.05 + i * 0.005);
  const near = Array.from({ length: 200 }, (_, i) => 0.62 + i * 0.001);
  const all = [...new Set([...E, ...near])].sort((a, b) => a - b);
  save("resonance", plot({
    x: { from: 0, to: 6, ticks: [0, 1, 2, 3, 4, 5, 6].map((v) => [v, String(v)]), words: "energy, with both barriers 6 high" },
    y: { from: 1e-5, to: 1.6, log: true, ticks: [[1e-4, "0.0001"], [1e-2, "0.01"], [1, "1"]], words: "transmission" },
    lines: [{ points: E.map((e) => [e, one.T(e) ** 2]), dash: "6 5", stroke: SOFT }, { points: all.map((e) => [e, two.solve(e).T]) }],
    notes: [[0.82, 0.45, "both together"], [3.55, one.T(3.55) ** 2, "one after the other", { dy: -12, dx: -10 }]],
  }));
}

// --- a quantum measurement: how a reading becomes an estimate, and how wide the estimates are -------------------------------------------
{
  const { Pulses } = await import("../../demos/parts/meter-run.js");
  const { default: lab } = await import("../../demos/quantum-measurement.js");
  const { settle } = await import("../../demos/kit/define.js");
  const { lightOf } = await import("../../demos/parts/meter.js");
  const { randomFrom } = await import("../../demos/kit/run.js");
  /** Two plots side by side, each of half the width. */
  const beside = (h, ...two) => `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 760 ${h}">\n${two.map((svg, i) => svg.replace("<svg ", `<svg x="${380 * i}" y="0" width="380" height="${h}" `)).join("")}</svg>\n`;
  const run = (given, pulses, seed = 1) => {
    const it = new Pulses(settle(lab, { ...given, sending: "train", train: 40 }), { random: randomFrom(seed) });
    it.seek(pulses);
    return it.frame();
  };
  const ticks = (...all) => all.map((v) => [v, String(v).replace("-", "−")]);

  const f = run({ count: 16, amplitude: 2, phase: 0.4 }, 1);
  const [y, reach, line] = [1.9, 3.7, f.line.slope];
  const fits = f.curve.solve(y).sort((a, b) => a - b);
  console.log("folding: y =", y, "gives J_est =", y / line, "and fits", fits);
  const axes = [{ points: [[-reach * 316 / 284, 0], [reach * 316 / 284, 0]], stroke: LINE }, { points: [[0, -reach], [0, reach]], stroke: LINE }];
  const h = 380;
  const round = 316 / 284; // so that the circle is one
  save("measurement-folding", beside(h,
    plot({
      w: 380, h, box: [46, 44, 18, 52],
      x: { from: -reach * round, to: reach * round, ticks: ticks(-2, 0, 2), words: "x" },
      y: { from: -reach, to: reach, ticks: ticks(-2, 0, 2), words: "y, the middle of the light for each m" },
      lines: [...axes, { points: Array.from({ length: 91 }, (_, i) => [2 * Math.SQRT2 * Math.cos(i * Math.PI / 45), 2 * Math.SQRT2 * Math.sin(i * Math.PI / 45)]), stroke: SOFT, dash: "2 4" },
        ...f.curve.middles.map((at) => ({ points: [at], dots: true })), { points: [[-reach * round, y], [reach * round, y]], dash: "6 5" }],
      notes: [...f.curve.middles.slice(0, 9).map(([a, b], i) => [a * 1.17, b * 1.17, String(8 - i), { anchor: "middle", dy: 5, fill: SOFT }]), [4, y, "reading", { dy: -7, anchor: "end" }]],
    }),
    plot({
      w: 380, h, box: [46, 44, 18, 52],
      x: { from: -8, to: 8, ticks: ticks(-8, -4, 0, 4, 8), words: "m" },
      y: { from: -reach, to: reach, ticks: ticks(-2, 0, 2), words: "mean reading for each m" },
      lines: [...[-1, 1].map((s) => ({ points: [[s * Math.PI / 0.8, -reach], [s * 8, -reach], [s * 8, reach], [s * Math.PI / 0.8, reach]], fill: LINE })),
        { points: f.curve.line.filter((_, i) => i % 2 === 0) }, { points: [-reach / line, reach / line].map((m) => [m, line * m]), stroke: SOFT, dash: "6 5" }, { points: [[-8, y], [8, y]], dash: "6 5" },
        ...[y / line, ...fits].map((m) => ({ points: [[m, y]], dots: true }))],
      notes: [[y / line, y, "Jₑₛₜ", { dx: -24, dy: -9 }], [7.9, y, "fits as well", { anchor: "end", dy: -9, dx: 0 }], [reach / line, reach, "straight line", { dx: -8, dy: 14, anchor: "end", fill: SOFT }], [5.9, -2.6, "past 90°", { anchor: "middle", fill: SOFT }]],
    })));

  save("measurement-widths", beside(300, ...[[1, 12, "α = 1: weak pulses"], [3, 6, "α = 3"]].map(([amplitude, top, words]) => {
    const { record } = run({ count: 40, amplitude, phase: 0.05 }, 40);
    console.log("widths:", amplitude, [1, 2, 5, 10, 20, 40].map((k) => [k, record[k - 1].before.spread, record[k - 1].width, record[k - 1].correlation].map((v) => +v.toFixed(2)).join(" ")).join(", "));
    const { noise } = record[0];
    return plot({
      w: 380, h: 300, box: [46, 44, 18, 52],
      x: { from: 1, to: 40, ticks: ticks(1, 10, 20, 30, 40), words: "pulse" },
      y: { from: 0, to: top, ticks: ticks(...[0, 1, 2, 3].map((v) => (v * top) / 3)), words },
      lines: [{ points: record.map((r, i) => [i + 1, r.width]) }, { points: [[1, noise], [40, noise]], stroke: SOFT, dash: "6 5" }, { points: record.map((r, i) => [i + 1, r.before.spread]) }],
      notes: [[38, record[37].width, "width of p(Jₑₛₜ)", { dy: -12, anchor: "end" }], [38, noise, "light alone", { dy: 18, anchor: "end", fill: SOFT }], [38, record[30].before.spread, "width of P(Jz)", { dy: -12, anchor: "end" }]],
    });
  })));

  // From a hundred fully mixed atoms towards one split, by equal pulses and by picked ones
  const mixed = { count: 100, preparation: "mixed", amplitude: 3 };
  const [runs, upTo] = [40, 10];
  const ways = [{ phase: 0.031 }, { tune: "best" }].map((way) => {
    const all = Array.from({ length: runs }, (_, i) => run({ ...mixed, ...way }, upTo, i + 1).record).map((record) => [record[0].before.spread, ...record.map((r) => r.spread)]);
    return all[0].map((_, i) => all.map((one) => one[i]).sort((a, b) => a - b)[runs / 2]);
  });
  console.log("fastest: spread after 0 … 10 pulses", ...ways.map((w) => w.map((v) => v.toFixed(2)).join(" ")));
  const { Telling } = await import("../../demos/parts/telling.js");
  const light = lightOf(settle(lab, mixed));
  const tells = new Telling(light);
  const spreads = [["at the start", Array.from({ length: 101 }, () => 1 / 101)], ["atoms at ±3", null, 3], ["atoms at ±1", null, 1]].map(([words, chances, wide]) => {
    const P = chances ?? Array.from({ length: 101 }, (_, i) => Math.exp(-((i - 50) ** 2) / (2 * wide * wide)));
    const all = P.reduce((a, b) => a + b, 0);
    const strengths = Array.from({ length: 90 }, (_, i) => 0.003 * (1.6 / 0.003) ** (i / 89));
    return [words, strengths.map((phase) => [phase, tells.bits(P.map((v) => v / all), { phase, angle: Math.PI / 2, push: false })])];
  });
  console.log("fastest: 85% of the most is reached at", ...spreads.map(([words, at]) => `${words}: ${at.find(([, v]) => v >= 0.85 * Math.max(...at.map((a) => a[1])))[0].toFixed(3)}`));
  save("measurement-fastest", beside(320,
    plot({
      w: 380, h: 320, box: [46, 44, 18, 52],
      x: { from: 0, to: upTo, ticks: ticks(0, 2, 4, 6, 8, 10), words: "pulses" },
      y: { from: 0.05, to: 40, log: true, ticks: ticks(0.1, 1, 10), words: "spread of Jz, median" },
      lines: [{ points: ways[0].map((v, i) => [i, v]), stroke: SOFT, dash: "6 5", dots: true }, { points: ways[1].map((v, i) => [i, v]).filter(([, v]) => v >= 0.05), dots: true }],
      notes: [[10, ways[0][10], "equal pulses", { anchor: "end", dy: -26, fill: SOFT }], [3, ways[1][3], "picked ones", { anchor: "end", dx: -12, dy: 8 }]],
    }),
    plot({
      w: 380, h: 320, box: [46, 44, 18, 52],
      x: { from: 0.003, to: 1.6, log: true, ticks: ticks(0.003, 0.03, 0.3), words: "strength φ" },
      y: { from: 0, to: 2.8, ticks: ticks(0, 1, 2), words: "bits that a pulse tells" },
      lines: [...spreads.map(([, points], i) => ({ points, ...[{ dash: "2 4" }, { dash: "6 5" }, {}][i] })), { points: [[0.003, 0.5 * Math.log2(37)], [1.6, 0.5 * Math.log2(37)]], stroke: SOFT }],
      notes: [[0.0085, 1.05, "start", { anchor: "end", dx: -6 }], [0.07, 1.05, "±3", { anchor: "end", dx: -6 }], [0.24, 0.62, "±1", { anchor: "end", dx: -8 }], [0.0035, 0.5 * Math.log2(37), "no pulse tells more", { dy: -8, fill: SOFT }]],
    })));

  // What a small push does to light that is Gaussian, and to light that is not
  const wave = (n, q) => (n ? (2 * q * q - 1) / Math.sqrt(2) : 1) * Math.exp(-q * q / 2) / Math.PI ** 0.25;
  const across = Array.from({ length: 161 }, (_, i) => -4 + i / 20);
  save("measurement-gaussian", beside(300, ...[[0, "coherent light"], [2, "two photons"]].map(([n, words]) => plot({
    w: 380, h: 300, box: [46, 44, 18, 52],
    x: { from: -4, to: 4, ticks: ticks(-4, -2, 0, 2, 4), words: "reading y" },
    y: { from: 0, to: 0.62, ticks: ticks(0, 0.2, 0.4, 0.6), words },
    lines: [{ points: across.map((q) => [q, wave(n, q) ** 2]), stroke: SOFT, dash: "6 5" }, { points: across.map((q) => [q, wave(n, q - 0.25) ** 2]) }],
    notes: n ? [[0.95, 0.03, "dark", { dx: 12, dy: 0 }]] : [[0.7, 0.45, "pushed", { dx: 12 }], [-0.6, 0.45, "not pushed", { anchor: "end", dx: -12, fill: SOFT }]],
  }))));
}
