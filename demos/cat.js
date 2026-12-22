// A cat state in phase space: its Wigner function as a surface that sinks below the floor where it is negative.

import { $, Turntable, chartOn, graphics, onlyFlat, percent, picked, pin, playButton, polyline, resize, still, whileVisible } from "./page.js";
import { PlainSurface } from "./plain.js";
import { CAT, CatState } from "./sim.js";
import { Surface, fit, project } from "./surface.js";
import { demo } from "./tabs.js";

const SECONDS = 6.5; // one turn of the oscillator on the page
const RELIEF = 4.2;

demo("cat", () => {
  const canvas = $("w-view");
  const slider = $("w-time");
  const chart = $("w-chart");
  const { turns } = CAT;
  let cat;
  let now; // the state on show
  let at = still ? 0.12 : 0; // turns since the start
  let playing = !still;
  let held = false;
  let moved = true;
  let dirty = true;
  let rest = 0;
  const g = graphics(canvas, $("w-notice"), (gl) => {
    moved = true;
    return new Surface(gl, { lines: 2, signed: true });
  }, (context) => new PlainSurface(context, { lines: 2 }));
  const table = new Turntable(canvas, { above: $("w-above"), moved: () => (dirty = true) });
  if (g.made?.flat) onlyFlat(canvas, $("w-notice"), $("w-above"));

  const turnsOf = (v) => (v === Infinity ? "never" : `${v < 10 ? v.toFixed(2) : Math.round(v)} turns`);
  const build = () => {
    const loss = +$("w-loss").value / 100;
    const alpha = +$("w-alpha").value;
    const phase = { even: 0, between: Math.PI / 2, odd: Math.PI }[picked("w-kind")];
    cat = new CatState({ alpha, phase, loss });
    $("w-alpha-o").value = `${(2 * Math.SQRT2 * alpha).toFixed(1)} x₀`;
    $("w-loss-o").value = `${+$("w-loss").value}%`;
    const halves = cat.halves();
    $("w-half").textContent = halves ? turnsOf(halves.interference) : "never, with no loss";
    $("w-half-energy").textContent = halves ? turnsOf(halves.energy) : "never, with no loss";
    moved = true;
  };
  const show = () => {
    now = cat.at(at, picked("w-frame") === "riding");
    g.made?.setField(cat.grid, now.data);
    $("w-left").textContent = percent(now.coherence);
    $("w-energy").textContent = percent(now.energy);
    $("w-lowest").textContent = now.lowest > -5e-4 ? "nowhere negative" : `−${Math.abs(now.lowest).toFixed(2)}`;
    $("w-time-o").value = `${at.toFixed(2)} turns`;
    slider.value = at;
    drawChart();
    dirty = true;
  };
  const drawChart = () => {
    const { c, w, h } = chartOn(chart);
    const x = (i) => (i / (now.density.length - 1)) * w;
    const y = (v) => h - 1 - (v / 1.16) * (h - 4);
    c.beginPath();
    c.moveTo(0, h);
    now.density.forEach((v, i) => c.lineTo(x(i), y(v)));
    c.lineTo(w, h);
    c.fillStyle = "#34323f";
    c.fill();
    polyline(c, Array.from(now.density, (v, i) => [x(i), y(v)]), "#fff", 2);
  };
  const draw = () => {
    dirty = false;
    const { width, height } = canvas;
    const surface = g.made;
    if (!surface) return;
    const aspect = width / height;
    // The state goes round in a disc, so that is what has to fit.
    const edge = Math.SQRT2 * cat.alpha + 2;
    const disc = Array.from({ length: 24 }, (_, i) => [edge * Math.cos((i * Math.PI) / 12), edge * Math.sin((i * Math.PI) / 12), 0]);
    const corners = (up) => [...disc, [0, 0, RELIEF * up]];
    const ends = [[$("w-x"), [edge, 0, 0]], [$("w-p"), [0, edge, 0]]];
    if (surface.flat) {
      surface.draw({ width, height, yaw: 0, points: corners(0), gain: 4 });
      const m = surface.at;
      pin(ends.map(([e, [x, y]]) => [e, [(2 * (m[0] * x + m[2] * y + m[4])) / width - 1, 1 - (2 * (m[1] * x + m[3] * y + m[5])) / height]]));
      return;
    }
    const { yaw, pitch, flat } = table.angles({ yaw: -0.5, pitch: 0.72, above: 0 });
    const view = fit(corners(1 - flat), { yaw, pitch, aspect });
    surface.draw({ width, height, view, relief: RELIEF * (1 - flat), gain: 4 });
    pin(ends.map(([e, p]) => [e, project(view.matrix, p)]));
  };

  playButton($("w-play"), playing, (p) => (playing = p));
  $("w-again").addEventListener("click", () => {
    at = 0;
    moved = true;
  });
  $("w-form").addEventListener("submit", (e) => e.preventDefault());
  $("w-form").addEventListener("input", build);
  slider.addEventListener("input", () => {
    at = +slider.value;
    moved = true;
  });
  slider.addEventListener("pointerdown", () => (held = true));
  addEventListener("pointerup", () => (held = false));
  new ResizeObserver(() => now && drawChart()).observe(chart);
  build();
  whileVisible(canvas, (seconds) => {
    if (resize(canvas)) dirty = true;
    if (playing && !held) {
      if (at >= turns) {
        rest += seconds;
        if (rest > 1.5) [at, rest] = [0, 0];
      } else at = Math.min(at + seconds / SECONDS, turns);
      moved = true;
    }
    table.advance(seconds);
    if (moved) show();
    moved = false;
    if (dirty) draw();
  });
});
