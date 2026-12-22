// The double slit, built up one detection at a time: on its own (key "s"), and with a solenoid behind its wall (key "f"), whose
// field no electron ever enters.

import { $, Stage, box, count, onChange, percent, picked, resize, slab } from "./page.js";
import { SLITS, fringePhase, sampleRow } from "./sim.js";

const ring = ([x, y], r, n = 48) => Array.from({ length: n }, (_, i) => [x + r * Math.cos((2 * Math.PI * i) / n), y + r * Math.sin((2 * Math.PI * i) / n)]);

export function slitDemo(key) {
  const tube = key === "f";
  const el = (name) => $(`${key}-${name}`);
  const ROOM = 60000; // dots drawn; past that the chart still counts
  const REACH = 24; // half the width of the screen
  const TALL = 9;
  const BINS = 72;
  const dots = new Float32Array(3 * ROOM);
  let hits = 0;
  let fired = 0;
  let bins = new Float64Array(BINS);
  let pass = null; // where this pass has got to: thresholds still to be crossed, and what has arrived
  let without = null; // the same distribution with no flux
  let whole = null; // the finished distribution, once one pass has shown it

  const read = () => (tube
    ? { flux: +el("flux").value, separation: +el("separation").value, k: (2 * Math.PI) / +el("wave").value }
    : { open: picked("s-open"), separation: +el("separation").value, width: +el("width").value, k: (2 * Math.PI) / +el("wave").value });
  const show = () => {
    const p = read();
    el("separation-o").value = p.separation.toFixed(2);
    el("wave-o").value = (+el("wave").value).toFixed(2);
    if (!tube) {
      el("width-o").value = p.width.toFixed(1);
      return;
    }
    el("flux-o").value = `${p.flux.toFixed(2)} h/e`;
    el("expected").textContent = `${Math.round(360 * p.flux) % 360}°`;
    el("story").textContent = p.flux % 1 === 0
      ? p.flux === 0
        ? "With no current in the coil this is an ordinary double slit."
        : `A whole number of flux quanta turns the two paths against each other by full circles, so the fringes are back where they were.`
      : p.flux % 1 === 0.5
        ? "Half a flux quantum puts the two paths exactly out of step. Where the brightest band was, there is now a dark one."
        : "The two paths pick up different phases as they pass the coil on either side, so the fringes slide along under the same envelope.";
  };
  const clear = () => {
    without = null;
    if (tube) el("measured").textContent = "after one pass";
    hits = 0;
    fired = 0;
    bins = new Float64Array(BINS);
    stage?.surface?.setDots(dots, 0);
    tell();
  };
  const tell = () => {
    el("hits").textContent = count(hits);
    el("fired").textContent = count(fired);
    chart();
  };
  const land = (weights, total, n, { y, dy }) => {
    for (let i = 0; i < n; i++) {
      const at = sampleRow(weights, total, y, dy);
      if (Math.abs(at) > REACH) continue; // beyond the ends of the screen: a miss
      if (hits < ROOM) dots.set([SLITS.screen, at, 0.35 + (TALL - 0.7) * Math.random()], 3 * hits);
      bins[Math.min(BINS - 1, Math.floor(((at + REACH) / (2 * REACH)) * BINS))]++;
      hits++;
    }
  };
  let grid = null;
  const chart = () => {
    const canvas = el("chart");
    resize(canvas);
    const c = canvas.getContext("2d");
    const { width: w, height: h } = canvas;
    const ratio = w / Math.max(canvas.clientWidth, 1);
    c.clearRect(0, 0, w, h);
    c.fillStyle = "#5d5a6b";
    c.fillRect(0, h - ratio, w, ratio);
    const curve = whole ?? pass?.arrived;
    if (!grid || !curve) return;
    // The line is the chance of a dot per bin, scaled to the dots counted so far.
    const total = curve.reduce((s, v) => s + v, 0);
    const scale = (hits || 1) / Math.max(total, 1e-12);
    const perBin = (2 * REACH) / BINS / grid.dy;
    const trace = (p, k) => {
      const out = [];
      for (let j = 0; j < grid.ny; j++) {
        if (Math.abs(grid.y[j]) <= REACH) out.push([((grid.y[j] + REACH) / (2 * REACH)) * w, p[j] * k * perBin]);
      }
      return out;
    };
    const line = trace(curve, scale);
    const other = without && whole ? trace(without, scale) : [];
    const top = Math.max(...bins, ...line.map((p) => p[1]), ...other.map((p) => p[1]), 1e-9) * 1.06;
    c.fillStyle = "#8b8798";
    const step = w / BINS;
    bins.forEach((n, i) => c.fillRect(i * step + 0.5 * ratio, h - ratio - (n / top) * (h - 4 * ratio), step - ratio, (n / top) * (h - 4 * ratio)));
    if (total < 1e-6) return;
    c.lineJoin = "round";
    for (const [points, style, width, dash] of [[other, "#a9a6b6", 1.5, [4, 4]], [line, "#fff", 2, []]]) {
      c.beginPath();
      points.forEach(([x, v], i) => c[i ? "lineTo" : "moveTo"](x, h - ratio - (v / top) * (h - 4 * ratio)));
      c.setLineDash(dash.map((d) => d * ratio));
      c.strokeStyle = style;
      c.lineWidth = width * ratio;
      c.stroke();
    }
    c.setLineDash([]);
  };
  let shape = "";
  const stage = new Stage({
    key,
    kind: "slits",
    speed: () => 5.6 / read().k,
    view: (aspect) => (aspect > 1 ? { yaw: -0.78, pitch: 0.5, above: 0 } : { yaw: -0.9, pitch: 0.62, above: -Math.PI / 2 }),
    relief: 5,
    gain: 4,
    cut: SLITS.screen,
    corners: (h) => [...box(-15, 0, -REACH + 6, REACH - 6, (tube ? 5 : 2) * h), ...box(SLITS.screen, SLITS.screen, -REACH, REACH, TALL * h)],
    params: read,
    onScene: (scene, surface) => {
      grid = scene.grid;
      const now = JSON.stringify(read());
      if (now !== shape) {
        shape = now;
        whole = null;
        clear();
      }
      if (!tube) el("fringe").textContent = read().open === "both" ? scene.fringe.toFixed(1) : "one slit, no fringes";
      surface?.setScreen(SLITS.screen, -REACH, REACH, TALL);
      surface?.setDots(dots, Math.min(hits, ROOM));
      const [a, b] = SLITS.wall;
      const walls = [];
      let from = -REACH;
      for (const [lo, hi] of [...scene.slits].sort((p, q) => p[0] - q[0])) {
        walls.push(slab(a, b, from, lo, 5));
        from = hi;
      }
      walls.push(slab(a, b, from, REACH, 5));
      if (tube) {
        const { at, radius, shield } = SLITS.tube;
        walls.push({ outline: ring(at, shield), height: 7.5 });
        const on = Math.min(Math.abs(read().flux), 2);
        walls.push({ outline: ring(at, radius), height: 9, light: 0.12 + 0.3 * on });
      }
      return walls;
    },
    onFrame: ({ clicks, inTube, without: plain }) => {
      if (tube) el("inside").textContent = inTube < 1e-6 ? "less than 1 in a million" : percent(inTube);
      if (plain) without = plain;
      if (!pass || pass.run !== stage?.run) {
        // Each particle fired gets a uniform number, and leaves its dot when the total chance of arrival passes it.
        const n = +picked(`${key}-rate`);
        pass = { run: stage?.run, left: Array.from({ length: n }, () => Math.random()).sort((p, q) => q - p), sum: 0, arrived: new Float64Array(grid.ny) };
        fired += n;
      }
      const fresh = clicks.map((v, j) => Math.max(v - pass.arrived[j], 0));
      const total = fresh.reduce((s, v) => s + v, 0);
      pass.sum += total;
      pass.arrived = clicks;
      let n = 0;
      while (pass.left.length && pass.left[pass.left.length - 1] < pass.sum) {
        pass.left.pop();
        n++;
      }
      land(fresh, total, n, grid);
      pass.landed ||= n > 0;
      el("flight").hidden = pass.landed;
      if (n) stage.surface?.setDots(dots, Math.min(hits, ROOM));
      el("line-note").hidden = whole !== null;
      tell();
    },
    onPass: ({ clicks }, scene) => {
      el("flight").hidden = true;
      whole = clicks;
      if (tube) {
        const moved = without ? fringePhase(clicks, without, scene.grid.y, scene.fringe) : 0;
        el("measured").textContent = `${Math.round(moved) % 360}°`;
      }
      el("line-note").hidden = true;
      chart();
    },
  });
  onChange(el("form"), stage, show);
  el("again").addEventListener("click", () => {
    clear();
    stage.restart(); // so that the count of particles fired starts with this pass
  });
  new ResizeObserver(chart).observe(el("chart"));
  show();
}
