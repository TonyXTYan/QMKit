// A quantum eraser, one simulated pair at a time: every signal photon on the screen, and below it the same dots sorted by what
// their partners answered. Drawn on a 2D canvas everywhere. The colour of a sorted dot is the phase between the two paths that its
// partner's answer picks out, and it fades to grey where the answer says nothing about the phase.

import { css, phaseColour } from "./colour.js";
import { $, chartOn, count, picked, playButton, polyline, resize, still, whileVisible } from "./page.js";
import { ERASER, EraserRun, WAITING } from "./sim.js";
import { demo } from "./tabs.js";

const FLIGHT = 0.7; // seconds a drawn pair takes
const DRAWN = 5; // pairs drawn in flight each second at most
const DOTS = 12000; // pairs drawn as dots; the rest are only counted
const GREY = "#c9c6d4";
const SANS = "13px -apple-system, 'Segoe UI', Roboto, sans-serif";

demo("eraser", () => {
  const canvas = $("e-view");
  let run;
  let playing = !still;
  let dirty = true;
  let owed = 0;
  let sinceDrawn = 0;
  let flying = null; // the pair drawn in flight: { x, answer, age }
  let layers = null; // the dots of each row, drawn once and kept
  let dotted = 0;

  const read = () => ({
    turn: +$("e-turn").value, phase: +$("e-phase").value, coherence: +$("e-coherence").value / 100, separation: +$("e-separation").value,
    later: picked("e-when") === "later",
  });
  const show = () => {
    const { turn, phase, coherence, separation, later } = read();
    const reads = turn === 0 || turn === 90;
    $("e-turn-o").value = `${turn}°, ${reads ? "reads the path" : turn === 45 ? "erases the path" : "a bit of each"}`;
    $("e-phase-o").value = `${phase}°`;
    $("e-coherence-o").value = `${Math.round(100 * coherence)}%`;
    $("e-separation-o").value = `${separation.toFixed(2)} mm`;
    $("e-measure").hidden = !later;
    $("e-story").textContent = coherence === 0
      ? "These pairs share the path and nothing more, like two copies of one note. You can read a copy, but no question put to it brings fringes back."
      : later
        ? "The dots are already on the screen while their partners wait. Pick a polariser angle, then measure the partners. No dot moves. Your choice only decides how they sort."
        : reads
          ? "At this angle the partner's answer names the slit, and neither pile of dots has fringes."
          : turn === 45
            ? "At this angle the partner's answer says nothing about the slit, only about the phase between the two paths. Sorted by it, the same dots make fringes in one pile and the opposite fringes in the other."
            : "At this angle the answer says a little about the slit and a little about the phase. The surer the slit, the fainter the fringes.";
  };
  const redot = () => {
    layers = null;
    dirty = true;
  };
  const restart = () => {
    run = new EraserRun(read());
    owed = 0;
    flying = null;
    if (still) run.fire(3000, read());
    show();
    redot();
  };
  const numbers = () => {
    const { sorted, all } = run.contrast();
    const percent = (v) => `${v < -0.0005 ? "−" : ""}${(100 * Math.abs(v)).toFixed(1)}%`;
    const answered = run.n - run.waiting;
    $("e-sorted").textContent = answered >= 50 ? `${Math.round(100 * Math.min(Math.max(sorted.value, 0), 1))}%` : "–";
    $("e-sorted-error").textContent = answered >= 50 ? `± ${(100 * sorted.error).toFixed(1)}%` : "";
    $("e-all").textContent = run.n >= 50 ? `${percent(all.value)} ± ${(100 * all.error).toFixed(1)}%` : "too few dots yet";
    $("e-expected").textContent = percent(run.visibility);
    $("e-slit").textContent = percent((1 + run.distinguishability) / 2);
    $("e-n").textContent = count(run.n);
    $("e-waiting").textContent = run.kept === ERASER.room && run.waiting === run.kept ? `${count(run.waiting)}, no room for more` : count(run.waiting);
    $("e-measure").disabled = run.waiting === 0;
  };

  /** The colours of the two sorted piles. */
  const colours = () => {
    const grey = 0.58;
    return [0, Math.PI].map((more) => css(phaseColour(Math.cos(run.phase + more), Math.sin(run.phase + more)).map((v) => grey + (v - grey) * run.visibility)));
  };
  const place = (w, h) => {
    const small = w < 620;
    const gutter = small ? 16 : Math.min(48, 0.04 * w);
    const strip = small ? 118 : Math.min(150, 0.22 * h);
    const left = small ? gutter : gutter + 150;
    const right = w - gutter;
    const gap = small ? 22 : 12;
    const height = (h - strip - 70 - 2 * gap) / 3;
    const rows = [0, 1, 2].map((i) => {
      const top = strip + i * (height + gap);
      return { top, bottom: top + height, split: top + 0.42 * height }; // dots above the split, bars below it
    });
    return { small, gutter, strip, left, right, rows };
  };
  const dots = (at, ratio, colour) => {
    const [wide, tall] = [Math.max(1, Math.round((at.right - at.left) * ratio)), Math.max(1, Math.round((at.rows[0].split - at.rows[0].top) * ratio))];
    if (!layers || layers[0].width !== wide || layers[0].height !== tall) {
      layers = [0, 1, 2].map(() => Object.assign(document.createElement("canvas"), { width: wide, height: tall }));
      dotted = 0;
    }
    const size = Math.max(1.5, 1.8 * ratio);
    const pens = layers.map((layer, i) => {
      const c = layer.getContext("2d");
      c.fillStyle = i === 0 ? GREY : colour[i - 1];
      c.globalAlpha = 0.75;
      return c;
    });
    for (; dotted < Math.min(run.kept, DOTS); dotted++) {
      const x = ((run.x[dotted] + ERASER.reach) / (2 * ERASER.reach)) * wide - size / 2;
      const y = ((dotted * 0.6180339887) % 1) * (tall - size); // spread up the band, which means nothing
      pens[0].fillRect(x, y, size, size);
      if (run.answer[dotted] !== WAITING) pens[1 + run.answer[dotted]].fillRect(x, y, size, size);
    }
  };

  const draw = () => {
    dirty = false;
    numbers();
    const { c, w, h } = chartOn(canvas);
    c.fillStyle = "#000";
    c.fillRect(0, 0, w, h);
    const at = place(w, h);
    const { small, gutter, strip, left, right, rows } = at;
    const { turn, separation, later } = read();
    const colour = colours();
    dots(at, canvas.width / Math.max(w, 1), colour);

    // The apparatus: the partner's polariser on the left, the pair's source, and on the right the slits and the screen seen from above.
    const beam = small ? 38 : strip * 0.42;
    const dial = small ? 28 : Math.min(strip * 0.3, 38);
    const dialX = gutter + dial + 2;
    const source = left + (right - left) * (small ? 0.42 : 0.36);
    const wall = right - (small ? 92 : 170);
    const screen = right - 4;
    const half = Math.max(9, separation * 34);
    polyline(c, [[dialX + dial, beam], [wall, beam]], "#34323f", 1);
    for (const s of [-1, 1]) polyline(c, [[source, beam], [wall, beam + (s * half) / 2], [screen, beam]], "#34323f", 1);
    for (const [y0, y1] of [[-dial, -half / 2 - 3], [-half / 2 + 3, half / 2 - 3], [half / 2 + 3, dial]]) {
      polyline(c, [[wall, beam + y0], [wall, beam + y1]], "#a9a6b6", 3);
    }
    polyline(c, [[screen, beam - dial], [screen, beam + dial]], "#f1eff6", 2);
    const glow = c.createRadialGradient(source, beam, 0, source, beam, 20);
    glow.addColorStop(0, "rgb(255 255 255 / 0.9)");
    glow.addColorStop(0.25, "rgb(255 255 255 / 0.35)");
    glow.addColorStop(1, "rgb(255 255 255 / 0)");
    c.fillStyle = glow;
    c.fillRect(source - 20, beam - 20, 40, 40);
    c.beginPath();
    c.arc(dialX, beam, dial, 0, 2 * Math.PI);
    c.fillStyle = "#0d0c11";
    c.fill();
    c.strokeStyle = "#5d5a6b";
    c.lineWidth = 1.5;
    c.stroke();
    const [dx, dy] = [Math.sin((turn * Math.PI) / 180) * dial * 0.8, Math.cos((turn * Math.PI) / 180) * dial * 0.8];
    polyline(c, [[dialX - dx, beam + dy], [dialX + dx, beam - dy]], "#fff", 2.5);
    c.font = SANS;
    c.textBaseline = "middle";
    c.fillStyle = "#a9a6b6";
    const caption = beam + dial + 14;
    c.textAlign = "left";
    c.fillText(later && run.waiting ? `${count(run.waiting)} partners wait` : "partner's polariser", gutter, caption);
    c.textAlign = "center";
    c.fillText("source", source, caption);
    c.textAlign = "right";
    c.fillText(small ? "slits, 16 mm of screen" : "slits and screen", right, caption);
    if (flying && flying.age < FLIGHT) {
      const s = flying.age / FLIGHT;
      const photon = (x, y) => {
        c.beginPath();
        c.arc(x, y, 4, 0, 2 * Math.PI);
        c.fillStyle = "#fff";
        c.fill();
      };
      // The signal goes by both slits. With a late question the partner stops short of the polariser.
      const path = wall - source + (screen - wall);
      const gone = s * path;
      for (const side of [-1, 1]) {
        const y = gone < wall - source ? (gone / (wall - source)) * (side * half) / 2 : (1 - (gone - wall + source) / (screen - wall)) * (side * half) / 2;
        photon(source + gone, beam + y);
      }
      photon(source - s * (source - dialX - dial - (later ? 16 : 0)), beam);
    }

    // Three rows of the same dots along the screen: all of them, and the two piles.
    const x = (mm) => left + ((mm + ERASER.reach) / (2 * ERASER.reach)) * (right - left);
    const points = Float64Array.from({ length: 401 }, (_, i) => (i / 200 - 1) * ERASER.reach);
    const curves = run.curves(points, run.n - run.waiting);
    const whole = run.curves(points, run.n).all;
    const lines = [whole, curves.plus, curves.minus];
    const bars = [run.all, ...run.sorted];
    const highest = Math.max(...bars[0], ...whole, 4) * 1.04;
    const reads = turn === 0 || turn === 90;
    const names = ["Every signal photon", reads ? "Partner says one slit" : "Partner answers +", reads ? "Partner says the other" : "Partner answers −"];
    rows.forEach(({ top, bottom, split }, i) => {
      const top2 = split + 4;
      const y = (v) => bottom - (v / highest) * (bottom - top2);
      c.fillStyle = "#0d0c11";
      c.fillRect(left, top, right - left, bottom - top);
      c.drawImage(layers[i], left, top + 2, right - left, split - top - 2);
      const step = (right - left) / ERASER.bins;
      c.globalAlpha = 0.55;
      c.fillStyle = i === 0 ? "#8b8798" : colour[i - 1];
      bars[i].forEach((n, b) => c.fillRect(left + b * step + 0.5, Math.max(y(n), top2), step - 1, bottom - Math.max(y(n), top2)));
      c.globalAlpha = 1;
      polyline(c, Array.from(points, (p, k) => [x(p), Math.max(y(lines[i][k]), top2)]), "#fff", 1.5);
      polyline(c, [[left, bottom], [right, bottom]], "#5d5a6b", 1);
      const total = i === 0 ? run.n : run.answered[i - 1];
      c.fillStyle = "#f1eff6";
      c.textAlign = "left";
      if (small) {
        c.fillText(names[i], left, top - 10);
        c.textAlign = "right";
        c.fillStyle = "#a9a6b6";
        c.fillText(count(total), right, top - 10);
      } else {
        c.fillText(names[i], gutter, (top + bottom) / 2 - 9);
        c.fillStyle = "#a9a6b6";
        c.fillText(count(total), gutter, (top + bottom) / 2 + 9);
      }
    });
    c.fillStyle = "#a9a6b6";
    c.textAlign = "right";
    if (!small) c.fillText("16 mm of screen", right, rows[2].bottom + 14); // on a phone the buttons reach that far
    if (flying && flying.age >= FLIGHT) {
      const ring = (row) => {
        c.beginPath();
        c.arc(x(flying.x), (rows[row].top + rows[row].split) / 2, 6, 0, 2 * Math.PI);
        c.strokeStyle = "#fff";
        c.lineWidth = 2;
        c.stroke();
      };
      ring(0);
      if (flying.answer !== WAITING) ring(1 + flying.answer);
    }
    drawBound();
  };
  /** What the answer tells of the slit against what it leaves of the fringes, inside the quarter circle that bounds them. */
  const drawBound = () => {
    const { c, w, h } = chartOn($("e-chart"));
    const size = h - 30; // leaves room for the ring at the top
    const [ox, oy] = [Math.min(38, w * 0.12), h - 20];
    const { sorted } = run.contrast();
    c.fillStyle = "rgb(255 255 255 / 0.06)";
    c.beginPath();
    c.moveTo(ox, oy);
    c.arc(ox, oy, size, -Math.PI / 2, 0);
    c.closePath();
    c.fill();
    polyline(c, Array.from({ length: 61 }, (_, i) => [ox + size * Math.sin((i * Math.PI) / 120), oy - size * Math.cos((i * Math.PI) / 120)]), "#a9a6b6", 1.5);
    polyline(c, [[ox, oy - size], [ox, oy], [ox + size, oy]], "#5d5a6b", 1);
    const [px, py] = [ox + size * run.distinguishability, oy - size * run.visibility];
    c.beginPath();
    c.arc(px, py, 7, 0, 2 * Math.PI);
    c.strokeStyle = "#a9a6b6";
    c.lineWidth = 1.5;
    c.stroke();
    if (run.n - run.waiting >= 50) {
      const v = Math.max(sorted.value, 0);
      polyline(c, [[px, oy - size * Math.min(v + sorted.error, 1.05)], [px, oy - size * Math.max(v - sorted.error, 0)]], "#fff", 2);
      c.beginPath();
      c.arc(px, oy - size * v, 3.5, 0, 2 * Math.PI);
      c.fillStyle = "#fff";
      c.fill();
    }
    c.textBaseline = "middle";
    c.fillStyle = "#a9a6b6";
    c.textAlign = "center";
    c.fillText("D", ox + size, oy + 11);
    c.textAlign = "right";
    c.fillText("V", ox - 14, oy - size + 5);
    c.textAlign = "left";
    c.fillStyle = "#f1eff6";
    c.fillText(`V² + D² = ${(run.visibility ** 2 + run.distinguishability ** 2).toFixed(2)}`, ox + size + 24, oy - size / 2);
  };

  playButton($("e-play"), playing, (p) => (playing = p));
  $("e-again").addEventListener("click", restart);
  $("e-measure").addEventListener("click", () => {
    run.measure();
    flying = null;
    redot();
  });
  $("e-form").addEventListener("submit", (e) => e.preventDefault());
  $("e-form").addEventListener("input", (e) => {
    const { turn, phase, later } = read();
    if (e.target.name === "e-rate") return;
    if (e.target.name === "e-when" || e.target.id === "e-coherence" || e.target.id === "e-separation") return restart();
    // Another question: the pairs already answered are spent, and the dots whose partners wait stay where they are.
    run.ask(turn, phase);
    flying = null;
    if (still && !later) run.fire(3000);
    show();
    redot();
  });
  restart();
  whileVisible(canvas, (seconds) => {
    if (resize(canvas)) dirty = true;
    if (playing) {
      owed += seconds * +picked("e-rate");
      const n = Math.floor(owed);
      owed -= n;
      sinceDrawn += seconds;
      if (flying) flying.age += seconds;
      if (n > 0) {
        const before = run.n;
        run.fire(n, read());
        if (sinceDrawn >= 1 / DRAWN && (!flying || flying.age >= FLIGHT + 0.25) && run.n > before && run.n === run.kept) {
          flying = { x: run.x[run.kept - 1], answer: run.answer[run.kept - 1], age: 0 };
          sinceDrawn = 0;
        }
      }
      dirty = true;
    }
    if (dirty) draw();
  });
});
