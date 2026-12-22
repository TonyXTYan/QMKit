// A qubit on the Bloch sphere, driven by hand or through the two textbook pulse sequences. Drawn on a 2D canvas everywhere.

import { css, phaseColour } from "./colour.js";
import { $, Turntable, chartOn, percent, picked, playButton, polyline, resize, still, whileVisible } from "./page.js";
import { Qubit, measure, rabiCurve, ramseyCurve, sequence } from "./sim.js";
import { demo } from "./tabs.js";

const PACE = 0.45; // µs of the qubit's time in each second of ours
const WINDOW = 4; // µs of Rabi drive before starting again, and of history kept in the hand-driven chart
const SHOTS = 100;
const SPAN = 1.5; // MHz of detuning either side in the Ramsey chart

/** The ball itself, shaded once for each view: hue is the angle round the equator, which is the phase between the two states. */
function ball(size, { right, up, back }) {
  const canvas = document.createElement("canvas");
  canvas.width = canvas.height = size;
  const c = canvas.getContext("2d");
  const image = c.createImageData(size, size);
  const light = [-0.4, 0.62, 0.67];
  for (let j = 0, q = 0; j < size; j++) {
    for (let i = 0; i < size; i++, q += 4) {
      const a = (2 * i + 1) / size - 1;
      const b = 1 - (2 * j + 1) / size;
      const r2 = a * a + b * b;
      if (r2 >= 1) continue;
      const d = Math.sqrt(1 - r2);
      const n = [0, 1, 2].map((k) => a * right[k] + b * up[k] + d * back[k]);
      const round = n[0] * n[0] + n[1] * n[1]; // sin²θ: a pole has no phase, so it has no colour
      const lit = 0.05 + 0.16 * Math.max(a * light[0] + b * light[1] + d * light[2], 0) + 0.34 * (1 - d) ** 2;
      const hue = phaseColour(n[0], n[1]);
      const [red, green, blue] = hue.map((v) => {
        const v1 = lit * (v * round + 0.5 * (1 - round));
        return 255 * (v1 <= 0.0031308 ? 12.92 * v1 : 1.055 * v1 ** (1 / 2.4) - 0.055);
      });
      image.data[q] = red;
      image.data[q + 1] = green;
      image.data[q + 2] = blue;
      image.data[q + 3] = 255 * Math.min(1, (1 - Math.sqrt(r2)) * size * 0.5);
    }
  }
  c.putImageData(image, 0, 0);
  return canvas;
}

demo("bloch", () => {
  const canvas = $("b-view");
  const chart = $("b-chart");
  const qubit = new Qubit();
  let playing = !still;
  let dirty = true;
  let mode;
  let set; // the sliders, in MHz and µs
  let plan;
  let rest = 0;
  let held = null; // the phase of the drive a finger is on
  let trail = [];
  let history = []; // [t, P₁]
  let dots = []; // Ramsey runs measured: [detuning, share found in 1]
  let skin = null;
  const table = new Turntable(canvas, { moved: () => (dirty = true) });
  Object.assign(table, { low: -1.2, high: 1.2 });

  const restart = () => {
    qubit.reset();
    trail = [[...qubit.v, false]];
    history = [[0, 0]];
    rest = 0;
    dirty = true;
  };
  const build = (e) => {
    const before = mode;
    mode = picked("b-mode");
    set = { rabi: +$("b-rabi").value, detuning: +$("b-detuning").value, wait: +$("b-wait").value, window: WINDOW };
    $("b-rabi-o").value = `${set.rabi.toFixed(2)} MHz`;
    $("b-detuning-o").value = `${set.detuning < 0 ? "−" : ""}${Math.abs(set.detuning).toFixed(2)} MHz`;
    $("b-wait-o").value = `${set.wait.toFixed(1)} µs`;
    const ramsey = mode === "ramsey";
    $("b-wait").disabled = !ramsey;
    $("b-wait").closest("label").classList.toggle("off", !ramsey);
    $("b-hands").hidden = mode !== "hand";
    plan = mode === "hand" ? null : sequence(mode, set);
    $("b-story").textContent = {
      hand: "Hold a button to shine the drive on the qubit, and let go to leave it alone. With some detuning it keeps turning about the poles while it waits. Try to land it on state 1.",
      rabi: "A steady drive walks the state from 0 to 1 and back. Detune the drive and the circle tilts, so it turns faster and no longer reaches 1.",
      ramsey: "A quarter turn, a wait, and another quarter turn. The wait turns any detuning into an angle, and the second pulse turns that angle into a probability. This is how atomic clocks are read.",
    }[mode];
    $("b-key").textContent = {
      hand: "How likely state 1 has been over the last few microseconds.",
      rabi: "Line: closed form. Bold: this run.",
      ramsey: `Line: closed form against detuning. Dots: runs measured ${SHOTS} times each. Drag the detuning to take more.`,
    }[mode];
    if (ramsey && (before !== mode || e?.target.id === "b-rabi" || e?.target.id === "b-wait")) dots = [];
    if (ramsey && e?.target.id === "b-detuning") take(ramseyCurve(set, set.detuning));
    if (mode !== "hand" || before !== mode) restart();
    dirty = true;
  };
  const take = (p) => {
    dots.push([set.detuning, measure(p, SHOTS)]);
    if (dots.length > 400) dots.shift();
  };
  const run = (time, on, phase = 0) => {
    // Short pieces, so that the trail is smooth.
    const n = Math.max(1, Math.ceil(time / 0.008));
    for (let i = 0; i < n; i++) {
      qubit.advance(time / n, { rabi: on ? set.rabi : 0, detuning: set.detuning, phase });
      trail.push([...qubit.v, on]);
      history.push([qubit.t, qubit.p1]);
    }
    if (trail.length > 900) trail.splice(0, trail.length - 900);
    if (history.length > 1400) history.splice(0, history.length - 1400);
  };
  const advance = (seconds) => {
    let time = seconds * PACE;
    if (mode === "hand") {
      if (held !== null || set.detuning !== 0) run(time, held !== null, held ?? 0);
      else history.push([(qubit.t += time), qubit.p1]);
      return;
    }
    while (time > 1e-9) {
      const piece = plan.along(qubit.t);
      if (!piece) break;
      const step = Math.min(time, piece.left);
      run(step, piece.on);
      time -= step;
      if (!plan.along(qubit.t) && mode === "ramsey") take(qubit.p1);
    }
    if (!plan.along(qubit.t) && (rest += seconds) > 1.4) restart();
  };

  const draw = () => {
    dirty = false;
    const { c, w, h } = chartOn(canvas);
    c.fillStyle = "#000";
    c.fillRect(0, 0, w, h);
    const { yaw, pitch } = table.angles({ yaw: 2.6, pitch: 0.32 });
    const [cy, sy, cp, sp] = [Math.cos(yaw), Math.sin(yaw), Math.cos(pitch), Math.sin(pitch)];
    const frame = { right: [cy, sy, 0], up: [-sy * sp, cy * sp, cp], back: [sy * cp, -cy * cp, sp] };
    const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
    // On a narrow screen the buttons run under the ball, in more rows when it is driven by hand.
    const [share, middle] = w >= 620 ? [0.37, 0.475] : mode === "hand" ? [0.26, 0.33] : [0.33, 0.43];
    const radius = Math.min(w * 0.36, h * share);
    const [x0, y0] = [w / 2, h * middle];
    const put = (v) => [x0 + radius * dot(v, frame.right), y0 - radius * dot(v, frame.up)];
    const near = (v) => dot(v, frame.back) >= 0;

    const size = Math.round(Math.min(2 * radius, 300));
    const key = [yaw, pitch, size].join();
    if (skin?.key !== key) skin = { key, canvas: ball(size, frame) };
    c.imageSmoothingEnabled = true;
    c.drawImage(skin.canvas, x0 - radius, y0 - radius, 2 * radius, 2 * radius);

    // Circles: the far half faint, the near half clear.
    const circle = (f) => {
      let [from, side] = [f(0), near(f(0))];
      let points = [put(from)];
      for (let i = 1; i <= 96; i++) {
        const v = f((i * Math.PI) / 48);
        points.push(put(v));
        if (near(v) !== side || i === 96) {
          polyline(c, points, side ? "rgb(255 255 255 / 0.32)" : "rgb(255 255 255 / 0.1)", 1);
          points = [put(v)];
          side = near(v);
        }
      }
    };
    circle((a) => [Math.cos(a), Math.sin(a), 0]);
    circle((a) => [Math.cos(a), 0, Math.sin(a)]);
    circle((a) => [0, Math.cos(a), Math.sin(a)]);
    const words = (text, v, gap = 1.16) => {
      const [x, y] = put(v.map((q) => q * gap));
      c.fillStyle = near(v) ? "#f1eff6" : "#8b8798";
      c.fillText(text, x, y);
    };
    c.textAlign = "center";
    c.textBaseline = "middle";
    c.font = "17px 'STIX Two Text', 'Times New Roman', serif";
    words("|0⟩", [0, 0, 1], 1.13);
    words("|1⟩", [0, 0, -1], 1.13);
    words("x", [1, 0, 0]);
    words("y", [0, 1, 0]);

    // The axis the state turns about while the drive is on.
    const driven = mode === "hand" ? held !== null : plan.along(qubit.t)?.on;
    const omega = driven ? set.rabi : 0;
    const size_ = Math.hypot(omega, set.detuning);
    if (size_ > 0) {
      const phase = held ?? 0;
      const axis = [omega * Math.cos(phase), omega * Math.sin(phase), set.detuning].map((v) => v / size_);
      polyline(c, [put(axis.map((v) => -v)), put(axis)], "rgb(255 255 255 / 0.5)", 1.5, [6, 6]);
    }

    for (let i = 1; i < trail.length; i++) {
      const [a, b] = [trail[i - 1], trail[i]];
      const age = (trail.length - i) / 900;
      c.globalAlpha = (near(b) ? 1 : 0.35) * (1 - age) ** 1.5;
      polyline(c, [put(a), put(b)], css(phaseColour(b[0], b[1])), b[3] ? 3 : 2);
    }
    c.globalAlpha = 1;
    const tip = put(qubit.v);
    const colour = Math.hypot(qubit.v[0], qubit.v[1]) < 0.02 ? "#fff" : css(phaseColour(qubit.v[0], qubit.v[1]));
    polyline(c, [[x0, y0], tip], "#fff", 3);
    c.beginPath();
    c.arc(...tip, 9, 0, 2 * Math.PI);
    c.fillStyle = colour;
    c.fill();
    c.lineWidth = 2;
    c.strokeStyle = "#fff";
    c.stroke();
    c.textAlign = "start";
    c.textBaseline = "alphabetic";

    $("b-p1").textContent = percent(qubit.p1);
    $("b-phase").textContent = Math.hypot(qubit.v[0], qubit.v[1]) < 0.02 ? "none at a pole" : `${Math.round(((Math.atan2(qubit.v[1], qubit.v[0]) * 180) / Math.PI + 360) % 360)}°`;
    $("b-clock").textContent = `${qubit.t.toFixed(2)} µs`;
    drawChart();
  };
  const drawChart = () => {
    const { c, w, h } = chartOn(chart);
    const y = (p) => h - 3 - p * (h - 8);
    polyline(c, [[0, y(0)], [w, y(0)]], "#5d5a6b", 1);
    const curve = (f) => Array.from({ length: 401 }, (_, i) => [(i / 400) * w, y(f(i / 400))]);
    if (mode === "ramsey") {
      const x = (d) => ((d + SPAN) / (2 * SPAN)) * w;
      c.fillStyle = "#8b8798";
      for (const [d, p] of dots) {
        c.beginPath();
        c.arc(x(d), y(p), 3, 0, 2 * Math.PI);
        c.fill();
      }
      polyline(c, curve((s) => ramseyCurve(set, (2 * s - 1) * SPAN)), "#fff", 2);
      polyline(c, [[x(set.detuning), 0], [x(set.detuning), h]], "rgb(255 255 255 / 0.45)", 1);
      return;
    }
    const from = mode === "hand" ? Math.max(0, qubit.t - WINDOW) : 0;
    if (mode === "rabi") polyline(c, curve((s) => rabiCurve(set, s * WINDOW)), "#a9a6b6", 1.5);
    polyline(c, history.filter(([t]) => t >= from).map(([t, p]) => [((t - from) / WINDOW) * w, y(p)]), "#fff", mode === "rabi" ? 3.5 : 2);
  };

  for (const [id, phase] of [["b-drive-x", 0], ["b-drive-y", Math.PI / 2]]) {
    const button = $(id);
    const press = (e) => {
      held = phase;
      if (e.pointerId !== undefined) button.setPointerCapture(e.pointerId);
      button.setAttribute("aria-pressed", "true");
      dirty = true;
    };
    const release = () => {
      held = null;
      button.setAttribute("aria-pressed", "false");
      dirty = true;
    };
    button.addEventListener("pointerdown", press);
    for (const end of ["pointerup", "pointercancel", "blur"]) button.addEventListener(end, release);
    button.addEventListener("contextmenu", (e) => e.preventDefault()); // a long press on a phone would open one
    button.addEventListener("keydown", (e) => {
      if (e.key !== " " && e.key !== "Enter") return;
      e.preventDefault();
      press(e);
    });
    button.addEventListener("keyup", release);
  }
  const play = playButton($("b-play"), playing, (p) => (playing = p));
  $("b-again").addEventListener("click", () => {
    dots = [];
    play(true);
    restart();
  });
  $("b-form").addEventListener("submit", (e) => e.preventDefault());
  $("b-form").addEventListener("input", build);
  new ResizeObserver(() => (dirty = true)).observe(chart);
  build();
  if (still && plan) run(0.6 * plan.total, true);
  whileVisible(canvas, (seconds) => {
    if (resize(canvas)) dirty = true;
    if (playing || held !== null) {
      advance(seconds);
      dirty = true;
    }
    if (dirty) draw();
  });
});
