// A Bell test, one simulated pair at a time. Drawn on a 2D canvas everywhere, in greys, because nothing here is a phase.

import { $, chartOn, count, percent, picked, playButton, polyline, resize, still, whileVisible } from "./page.js";
import { BELL, BellRun } from "./sim.js";
import { demo } from "./tabs.js";

const FLIGHT = 0.55; // seconds a drawn pair takes to reach its detectors
const DRAWN = 5; // pairs drawn each second at most; the rest are only counted

demo("bell", () => {
  const canvas = $("p-view");
  const sliders = ["p-a", "p-a2", "p-b", "p-b2"].map($);
  let test;
  let playing = !still;
  let dirty = true;
  let owed = 0;
  let sinceDrawn = 0;
  let flying = []; // drawn pairs: { setting, outcome, age }
  let last = null;

  const restart = () => {
    const quantum = picked("p-source") === "quantum";
    const angles = sliders.map((s) => +s.value);
    test = new BellRun({ angles, visibility: +$("p-quality").value / 100, source: quantum ? "quantum" : "local" });
    sliders.forEach((s, i) => ($(`${s.id}-o`).value = `${angles[i]}°`));
    $("p-quality-o").value = quantum ? `${$("p-quality").value}%` : "";
    $("p-quality").disabled = !quantum;
    $("p-quality").closest("label").classList.toggle("off", !quantum);
    $("p-story").textContent = quantum
      ? "Each pair leaves the source with its two spins opposite but neither one decided. Each side picks one of two directions at random and finds + or −."
      : "Here each pair leaves with a hidden direction that both carry, and each side answers from that and its own setting. However you turn the detectors, a model like this stays at 2 or below.";
    flying = [];
    last = null;
    owed = 0;
    if (still) test.fire(2000);
    dirty = true;
  };
  const show = () => {
    const { E, S, sigmaS } = test.estimate();
    const enough = test.n >= 20;
    $("p-s").textContent = enough ? S.toFixed(sigmaS < 0.02 ? 3 : 2) : "–";
    $("p-error").textContent = enough ? `± ${sigmaS.toFixed(sigmaS < 0.02 ? 3 : 2)}` : "± –";
    $("p-n").textContent = count(test.n);
    const above = (S - BELL.local) / sigmaS;
    $("p-verdict").textContent = !enough ? "too few pairs yet" : above > 1 ? `${above.toFixed(1)} standard errors above 2` : above > -1 ? "within one standard error of 2" : "below 2";
    $("p-limit").textContent = test.limit.toFixed(3);
    E.forEach((v, i) => {
      const n = test.counts[i].reduce((s, k) => s + k, 0);
      const signed = (x) => `${x < 0 ? "−" : "+"}${Math.abs(x).toFixed(2)}`;
      $(`p-e${i}`).textContent = n ? `${signed(v)}, expected ${signed(test.expected[i])}` : "–";
    });
  };

  const draw = () => {
    dirty = false;
    show();
    const { c, w, h } = chartOn(canvas);
    c.fillStyle = "#000";
    c.fillRect(0, 0, w, h);
    const small = w < 620;
    const gutter = small ? 16 : Math.min(48, 0.04 * w);
    const beam = h * (small ? 0.2 : 0.21);
    const dial = Math.min(h * 0.13, small ? 44 : 62);
    const ends = [gutter + dial + 6, w - gutter - dial - 6];
    const middle = w / 2;
    c.textBaseline = "middle";

    // The line of flight, the source, and a detector at each end with its two settings.
    polyline(c, [[ends[0] + dial, beam], [ends[1] - dial, beam]], "#34323f", 1);
    const glow = c.createRadialGradient(middle, beam, 0, middle, beam, 26);
    glow.addColorStop(0, "rgb(255 255 255 / 0.9)");
    glow.addColorStop(0.25, "rgb(255 255 255 / 0.35)");
    glow.addColorStop(1, "rgb(255 255 255 / 0)");
    c.fillStyle = glow;
    c.fillRect(middle - 26, beam - 26, 52, 52);
    const arrived = last && last.age >= FLIGHT ? last : null;
    ends.forEach((x, side) => {
      c.beginPath();
      c.arc(x, beam, dial, 0, 2 * Math.PI);
      c.fillStyle = "#0d0c11";
      c.fill();
      c.strokeStyle = "#5d5a6b";
      c.lineWidth = 1.5;
      c.stroke();
      const mine = arrived && (side === 0 ? arrived.setting >> 1 : arrived.setting & 1);
      [0, 1].forEach((k) => {
        const angle = (sliders[2 * side + k].value * Math.PI) / 180;
        const [dx, dy] = [Math.sin(angle), -Math.cos(angle)];
        const on = mine === k;
        polyline(c, [[x, beam], [x + dx * dial * 0.8, beam + dy * dial * 0.8]], on ? "#fff" : "#6d6a7a", on ? 3 : 1.5);
        c.font = "italic 16px 'STIX Two Text', 'Times New Roman', serif";
        c.textAlign = "center";
        c.fillStyle = on ? "#fff" : "#a9a6b6";
        c.fillText(["a", "a′", "b", "b′"][2 * side + k], x + dx * (dial + 13), beam + dy * (dial + 13));
      });
      if (arrived) {
        const plus = side === 0 ? arrived.outcome < 2 : arrived.outcome % 2 === 0;
        const bx = x + (side === 0 ? 1 : -1) * (dial + 30);
        c.beginPath();
        c.arc(bx, beam + dial * 0.75, 13, 0, 2 * Math.PI);
        c.fillStyle = plus ? "#fff" : "#000";
        c.fill();
        c.strokeStyle = "#fff";
        c.lineWidth = 1.5;
        c.stroke();
        c.font = "600 18px -apple-system, 'Segoe UI', Roboto, sans-serif";
        c.fillStyle = plus ? "#000" : "#fff";
        c.fillText(plus ? "+" : "−", bx, beam + dial * 0.75 + 1);
      }
    });
    for (const { age } of flying) {
      const s = Math.min(age / FLIGHT, 1);
      if (s >= 1) continue;
      ends.forEach((x, side) => {
        const to = x + (side === 0 ? dial : -dial);
        const px = middle + (to - middle) * s;
        const tail = middle + (to - middle) * Math.max(s - 0.14, 0);
        const g = c.createLinearGradient(tail, 0, px, 0);
        g.addColorStop(0, "rgb(255 255 255 / 0)");
        g.addColorStop(1, "rgb(255 255 255 / 0.9)");
        c.strokeStyle = g;
        c.lineWidth = 2.5;
        c.beginPath();
        c.moveTo(tail, beam);
        c.lineTo(px, beam);
        c.stroke();
        c.beginPath();
        c.arc(px, beam, 4.5, 0, 2 * Math.PI);
        c.fillStyle = "#fff";
        c.fill();
      });
    }

    // S against the number of pairs, from 10 on a logarithmic scale.
    const top = beam + dial + 40;
    const bottom = h - 84;
    const left = gutter + 34;
    const right = w - gutter - (small ? 4 : 120);
    const [low, high] = [0.8, 4.05];
    const decades = Math.max(3, Math.ceil(Math.log10(Math.max(test.n, 10)) * 1.0001));
    const x = (n) => left + ((Math.log10(n) - 1) / (decades - 1)) * (right - left);
    const y = (S) => bottom - ((Math.min(Math.max(S, low), high) - low) / (high - low)) * (bottom - top);
    c.font = "13px -apple-system, 'Segoe UI', Roboto, sans-serif";
    c.fillStyle = "#a9a6b6";
    for (let d = 1; d <= decades; d++) {
      polyline(c, [[x(10 ** d), bottom], [x(10 ** d), bottom + 5]], "#5d5a6b", 1);
      c.textAlign = d === decades ? "right" : "center";
      c.fillText(count(10 ** d), x(10 ** d) + (d === decades ? 6 : 0), bottom + 16);
    }
    c.textAlign = "right";
    for (const S of [1, 2, 3, 4]) c.fillText(String(S), left - 8, y(S));
    polyline(c, [[left, bottom], [right, bottom]], "#5d5a6b", 1);
    c.fillStyle = "rgb(255 255 255 / 0.05)";
    c.fillRect(left, y(BELL.local), right - left, bottom - y(BELL.local));
    polyline(c, [[left, y(BELL.local)], [right, y(BELL.local)]], "#fff", 1.5);
    polyline(c, [[left, y(BELL.quantum)], [right, y(BELL.quantum)]], "#a9a6b6", 1.5, [6, 6]);
    c.textAlign = small ? "right" : "left";
    const tag = small ? right : right + 10;
    c.fillStyle = "#f1eff6";
    c.fillText("local bound, 2", tag, y(BELL.local) + (small ? 12 : 0));
    c.fillStyle = "#a9a6b6";
    c.fillText("quantum, 2√2", tag, y(BELL.quantum) - (small ? 10 : 0));
    const line = [...test.history];
    if (test.n > 10) {
      const { S, sigmaS } = test.estimate();
      line.push([test.n, S, sigmaS]);
    }
    if (line.length > 1) {
      c.beginPath();
      line.forEach(([n, S, e], i) => c[i ? "lineTo" : "moveTo"](x(n), y(S + e)));
      for (const [n, S, e] of line.toReversed()) c.lineTo(x(n), y(S - e));
      c.fillStyle = "rgb(255 255 255 / 0.2)";
      c.fill();
      polyline(c, line.map(([n, S]) => [x(n), y(S)]), "#fff", 2.5);
      c.beginPath();
      c.arc(x(test.n), y(line.at(-1)[1]), 5, 0, 2 * Math.PI);
      c.fillStyle = "#fff";
      c.fill();
    }
  };

  playButton($("p-play"), playing, (p) => (playing = p));
  $("p-again").addEventListener("click", restart);
  $("p-best").addEventListener("click", () => {
    sliders.forEach((s, i) => (s.value = BELL.best[i]));
    restart();
  });
  $("p-form").addEventListener("submit", (e) => e.preventDefault());
  $("p-form").addEventListener("input", (e) => {
    if (e.target.name !== "p-rate") restart();
  });
  restart();
  whileVisible(canvas, (seconds) => {
    if (resize(canvas)) dirty = true;
    if (playing) {
      owed += seconds * +picked("p-rate");
      const n = Math.floor(owed);
      owed -= n;
      sinceDrawn += seconds;
      if (n > 0) {
        const shot = test.fire(n);
        if (sinceDrawn >= 1 / DRAWN) {
          flying.push({ ...shot, age: 0 });
          sinceDrawn = 0;
        }
      }
      for (const f of flying) {
        f.age += seconds;
        if (f.age >= FLIGHT) last = f;
      }
      flying = flying.filter((f) => f.age < FLIGHT);
      dirty = true;
    }
    if (dirty) draw();
  });
});
