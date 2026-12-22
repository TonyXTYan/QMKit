// Hydrogen's electron in one state or two at once, as a cloud coloured by phase.

import { $, Turntable, chartOn, graphics, onlyFlat, picked, pin, playButton, polyline, resize, still, whileVisible } from "./page.js";
import { PlainMap } from "./plain.js";
import { Atom, atomicUnits } from "./sim.js";
import { camera, project } from "./surface.js";
import { demo } from "./tabs.js";
import { Cloud } from "./volume.js";

const SECONDS = 4.5; // one swing on the page, whatever its real length

demo("hydrogen", () => {
  const canvas = $("h-view");
  const chart = $("h-chart");
  const units = atomicUnits();
  const numbers = (text) => (text === "none" ? null : text.split(",").map(Number));
  let atom;
  let at = still ? 0.15 : 0; // swings since the start
  let playing = !still;
  let dirty = true;
  const g = graphics(canvas, $("h-notice"), (gl) => {
    const cloud = new Cloud(gl);
    if (atom) cloud.setAtom(atom);
    dirty = true;
    return cloud;
  }, (context) => Object.assign(new PlainMap(context), { flat: true }));
  const table = new Turntable(canvas, { moved: () => (dirty = true) });
  Object.assign(table, { low: -1.45 });
  if (g.made?.flat) onlyFlat(canvas, $("h-notice"));

  const build = () => {
    const first = numbers(picked("h-first"));
    let second = numbers(picked("h-second"));
    const same = second && String(first) === String(second);
    if (same) second = null;
    atom = new Atom({ first, second, share: +$("h-share").value / 100 });
    $("h-share-o").value = second ? `${+$("h-share").value}%` : "";
    $("h-share").disabled = !second;
    $("h-share").closest("label").classList.toggle("off", !second);
    g.made?.setAtom?.(atom);

    const swings = second && atom.swing.some((v) => Math.hypot(v.re, v.im) > 1e-9);
    const fs = atom.period && atom.period * units.time;
    $("h-period").textContent = fs ? fs.toFixed(fs < 1 ? 3 : 2) : "still";
    $("h-period-name").textContent = fs ? "femtoseconds for one full beat" : second ? "the two energies are equal" : "one energy, so nothing beats";
    const ev = (e) => `−${Math.abs(e * units.energy).toFixed(2)} eV`;
    $("h-levels").textContent = [...new Set(atom.energies.map(ev))].join(" and ");
    const nm = fs && units.hc / (Math.abs(atom.turn) * units.energy);
    $("h-light").textContent = fs ? `${nm.toFixed(nm < 200 ? 1 : 0)} nm` : "none";
    $("h-across").textContent = `${Math.round(2 * atom.radius)} a₀, or ${(2 * atom.radius * units.length).toFixed(1)} nm`;
    $("h-story").textContent = same || !second
      ? "In a state of one energy only the phase turns, all of it together, so the cloud stands still for ever. Its colour still shows how the phase winds round the atom."
      : !atom.period
        ? "Both states have the same energy, so they never slip out of step. The cloud stays lopsided and still, which is how an electric field deforms an atom."
        : swings
          ? "Two energies at once, and the cloud swings from side to side. The moving charge is a tiny aerial, and it swings at exactly the frequency of the light the atom gives off when it drops from one level to the other."
          : "The cloud changes shape as the two states slip past each other, but its middle never moves. With no swinging charge, this jump gives off almost no light: it is a forbidden one.";
    dirty = true;
  };
  const drawChart = () => {
    const { c, w, h } = chartOn(chart);
    const swing = atom.swing ? Math.max(...atom.swing.map((v) => Math.hypot(v.re, v.im))) : 0;
    const top = Math.max(swing * 1.15, 1e-3 * atom.radius);
    const y = (v) => h / 2 - (v / top) * (h / 2 - 3);
    polyline(c, [[0, h / 2], [w, h / 2]], "#5d5a6b", 1);
    const curve = (axis) => Array.from({ length: 161 }, (_, i) => [(i / 160) * w, y(atom.mean((i / 160) * (atom.period ?? 0))[axis])]);
    polyline(c, curve(0), "#a9a6b6", 2, [5, 5]);
    polyline(c, curve(2), "#fff", 2);
    if (!atom.period) {
      const off = Math.hypot(...atom.mean(0));
      $("h-mean").textContent = off > 1e-9 ? `none, it stays ${off.toFixed(2)} a₀ off centre` : "none";
      return;
    }
    const x = (at % 1) * w;
    polyline(c, [[x, 0], [x, h]], "rgb(255 255 255 / 0.45)", 1);
    const mean = atom.mean(at * atom.period);
    for (const [axis, style] of [[0, "#a9a6b6"], [2, "#fff"]]) {
      c.beginPath();
      c.arc(x, y(mean[axis]), 4.5, 0, 2 * Math.PI);
      c.fillStyle = style;
      c.fill();
    }
    $("h-mean").textContent = swing > 1e-9 ? `${swing.toFixed(2)} a₀ either way` : "none";
  };
  const draw = () => {
    dirty = false;
    const { width, height } = canvas;
    const t = atom.period ? at * atom.period : 0;
    drawChart();
    if (!g.made) return;
    if (g.made.flat) {
      // The slice is square: draw it in the middle of the stage.
      const n = 180;
      const side = Math.min(width, height) * 0.96;
      const { context: c } = g.made;
      c.setTransform(1, 0, 0, 1, 0, 0);
      c.fillStyle = "#000";
      c.fillRect(0, 0, width, height);
      g.made.setField(n, n, atom.slice(t, n));
      // PlainMap runs rows down the page; z has to run up it.
      g.made.draw({ width: side, height: -side, upright: true, phase: true, gain: 3.2, left: (width - side) / 2, top: (height + side) / 2 });
      pin([[$("h-z"), [0, 0.93]]]);
      return;
    }
    const aspect = width / height;
    const { yaw, pitch } = table.angles({ yaw: 0.45, pitch: 0.2 });
    g.made.draw({ width, height, yaw, pitch, beat: -atom.turn * t });
    const { distance, lens } = Cloud.frame(aspect);
    const { matrix } = camera({ target: [0, 0, 0], yaw, pitch, distance, aspect: lens[0] / lens[1], fov: 2 * Math.atan(lens[1]) });
    pin([[$("h-z"), project(matrix, [0, 0, 0.78])]]);
  };
  playButton($("h-play"), playing, (p) => (playing = p));
  $("h-again").addEventListener("click", () => {
    table.yaw = null;
    table.pitch = null;
    dirty = true;
  });
  $("h-form").addEventListener("submit", (e) => e.preventDefault());
  $("h-form").addEventListener("input", build);
  new ResizeObserver(() => (dirty = true)).observe(chart);
  build();
  whileVisible(canvas, (seconds) => {
    // Every pixel is a walk through the atom, so this picture is drawn a little coarser than the others.
    if (resize(canvas, 1.25)) dirty = true;
    if (playing) {
      if (atom.period) {
        at = (at + seconds / SECONDS) % 1000;
        dirty = true;
      }
      if (!g.made?.flat && !still) {
        table.yaw = (table.yaw ?? 0.45) + seconds * 0.1;
        dirty = true;
      }
    }
    if (dirty) draw();
  });
});
