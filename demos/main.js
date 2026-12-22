import { css, phaseColour } from "./colour.js";
import "./bell.js";
import "./bloch.js";
import "./cat.js";
import "./eraser.js";
import "./ghost.js";
import "./hydrogen.js";
import { PlainMap } from "./plain.js";
import { $, Stage, box, graphics, onChange, percent, picked, playButton, resize, slab, still, whileVisible } from "./page.js";
import { TUNNEL, carpetState, carpetTexture, electron, returned } from "./sim.js";
import { slitDemo } from "./slits.js";
import { FlatMap } from "./surface.js";
import { demo, start } from "./tabs.js";

// --- tunnelling -----------------------------------------------------------------------------------------------------------------------
demo("tunnelling", () => {
  const read = () => ({
    shape: picked("t-shape"),
    energy: +$("t-energy").value,
    height: +$("t-height").value,
    size: +$("t-size").value,
    angle: +$("t-angle").value,
  });
  const show = () => {
    const { shape, energy, height, size, angle } = read();
    const pillar = shape === "pillar";
    const forward = energy * Math.cos((angle * Math.PI) / 180) ** 2;
    $("t-energy-o").value = energy.toFixed(1);
    $("t-height-o").value = height.toFixed(2);
    $("t-size-o").value = size.toFixed(2);
    $("t-angle-o").value = `${angle}°`;
    $("t-size-name").textContent = pillar ? "Pillar radius" : "Wall thickness";
    $("t-beyond-name").textContent = pillar ? "past the pillar" : shape === "double" ? "through both walls" : "through the wall";
    $("t-expected-row").hidden = pillar;
    $("t-mark").hidden = pillar;
    $("t-story").textContent = height === 0
      ? "With no wall there is nothing to tunnel through. The packet only spreads as it moves."
      : pillar
        ? "The wave splits round the pillar and the two halves interfere behind it, while rings spread out from the front."
        : shape === "double"
          ? "Two thin walls make a trap. At the right energy the waves inside build up, and the pair lets through more than you would expect from one wall after another."
          : forward < height
            ? "The packet has too little energy to climb the wall, so a classical particle would always bounce. Part of the wave gets through anyway."
            : "The packet has enough energy to clear the wall, so a classical particle would never bounce. Part of the wave turns back anyway.";
  };
  const stage = new Stage({
    key: "t",
    kind: "tunnelling",
    // About the same distance on screen each second, whatever the energy.
    speed: () => 5.2 / Math.sqrt(2 * read().energy),
    view: (aspect) => (aspect > 1 ? { yaw: -0.5, pitch: 0.6, above: 0 } : { yaw: -0.95, pitch: 0.72, above: -Math.PI / 2 }),
    relief: 6,
    gain: 2.2,
    corners: (h) => box(-18, 18, -11, 11, 4.5 * h),
    params: read,
    onScene: ({ edges, expected }) => {
      const { shape, height } = read();
      $("t-expected").textContent = expected === null ? "" : percent(expected);
      $("t-mark").style.left = percent(expected ?? 0);
      if (height === 0) return [];
      const tall = 0.8 + 0.45 * height;
      if (shape === "pillar") {
        const r = edges[1];
        const outline = Array.from({ length: 64 }, (_, i) => [r * Math.cos((i * Math.PI) / 32), r * Math.sin((i * Math.PI) / 32)]);
        return [{ outline, height: tall }];
      }
      const reach = TUNNEL.length[1] / 2;
      return edges.flatMap((e, i) => (i % 2 ? [] : [slab(e, edges[i + 1], -reach, reach, tall)]));
    },
    onFrame: ({ shares }) => {
      $("t-beyond").textContent = percent(shares.beyond);
      $("t-inside").textContent = percent(shares.inside);
      $("t-before").textContent = percent(shares.before);
      $("t-bar").style.width = percent(shares.beyond);
    },
  });
  onChange($("t-form"), stage, show);
  $("t-again").addEventListener("click", () => {
    stage.play(true);
    stage.restart();
  });
  show();
});

// --- the double slit, and the same with a flux tube behind it ------------------------------------------------------------------
demo("double-slit", () => slitDemo("s"));
demo("aharonov-bohm", () => slitDemo("f"));

// --- quantum carpet -------------------------------------------------------------------------------------------------------------------------
demo("carpet", () => {
  const COLUMNS = 256;
  const GAIN = 0.38;
  const upright = matchMedia("(max-width: 640px)");
  const view = $("c-view");
  const now = $("c-now");
  const line = $("c-line");
  const slider = $("c-time");
  const g = graphics(view, $("c-notice"), (gl) => new FlatMap(gl), (context) => new PlainMap(context));
  let playing = !still;
  let at = still ? 0.25 : 0; // the time shown, as a share of the window
  let state;
  let period;
  let span; // the window, as a share of the period
  let stale = true;
  let moved = true;

  const show = () => {
    const flat = picked("c-start") === "flat";
    for (const id of ["c-place", "c-width", "c-push"]) {
      $(id).disabled = flat;
      $(id).closest("label").classList.toggle("off", flat);
    }
    $("c-place-o").value = (+$("c-place").value).toFixed(2);
    $("c-width-o").value = (+$("c-width").value).toFixed(3);
    $("c-push-o").value = `${$("c-push").value} πħ/L`;
  };
  const weave = () => {
    stale = false;
    const made = carpetState({
      start: picked("c-start"),
      x0: +$("c-place").value,
      sigma: +$("c-width").value,
      momentum: +$("c-push").value,
    });
    ({ state, period } = made);
    span = +picked("c-window");
    $("c-levels").textContent = state.coeffs.length;
    const long = upright.matches ? view.height : view.width;
    const rows = Math.min(Math.max(Math.round(long), 512), 2048);
    if (g.made) g.made.setField(COLUMNS, rows, carpetTexture(state, 0, span * period, rows, COLUMNS));
    const marks = { 1: ["0", "¼ T", "½ T", "¾ T", "T"], 0.5: ["0", "⅛ T", "¼ T", "⅜ T", "½ T"], 0.125: ["0", "T/16", "⅛ T"] }[span];
    $("c-ticks").replaceChildren(...marks.map((text, i) => {
      const li = document.createElement("li");
      li.textContent = text;
      li.style[upright.matches ? "top" : "left"] = `${(100 * i) / (marks.length - 1)}%`;
      return li;
    }));
    moved = true;
  };
  const drawMap = () => {
    g.made?.draw({ width: view.width, height: view.height, upright: upright.matches, phase: picked("c-colour") === "phase", gain: GAIN });
  };
  const drawNow = () => {
    // |Ψ|² at the chosen time, along the same edge of the carpet that position runs along.
    const t = at * span * period;
    const c = now.getContext("2d");
    const { width: w, height: h } = now;
    const across = upright.matches;
    const n = 240;
    const data = carpetTexture(state, t, t, 1, n);
    const long = (across ? w : h) / n;
    const deep = across ? h : w;
    const phase = picked("c-colour") === "phase";
    c.clearRect(0, 0, w, h);
    for (let i = 0; i < n; i++) {
      const [re, im] = [data[2 * i], data[2 * i + 1]];
      const d = re * re + im * im;
      const reach = deep * (1 - Math.exp(-0.16 * d)) * 0.97;
      c.fillStyle = phase ? css(phaseColour(re, im)) : "#dfe2ee";
      // Position runs up the page beside the carpet, as it does in the map.
      if (across) c.fillRect(i * long, h - reach, long + 0.6, reach);
      else c.fillRect(w - reach, h - (i + 1) * long, reach, long + 0.6);
    }
    $("c-back").textContent = percent(returned(state, t));
    $("c-time-o").value = `${(at * span).toFixed(3)} T`;
    slider.value = at;
    line.style[across ? "top" : "left"] = `${100 * at}%`;
    line.style[across ? "left" : "top"] = "0";
  };
  const scrub = (e) => {
    const r = view.getBoundingClientRect();
    const p = upright.matches ? (e.clientY - r.top) / r.height : (e.clientX - r.left) / r.width;
    at = Math.min(Math.max(p, 0), 1);
    moved = true;
  };
  let held = false;
  view.addEventListener("pointerdown", (e) => {
    // Where time runs down the page, a finger's drag is a scroll; a tap still picks a time.
    if (e.pointerType === "touch" && upright.matches) return;
    held = true;
    view.setPointerCapture(e.pointerId);
    scrub(e);
  });
  view.addEventListener("pointermove", (e) => held && scrub(e));
  view.addEventListener("click", scrub);
  for (const end of ["pointerup", "pointercancel"]) view.addEventListener(end, () => (held = false));
  slider.addEventListener("input", () => {
    at = +slider.value;
    moved = true;
  });
  slider.addEventListener("pointerdown", () => (held = true));
  addEventListener("pointerup", () => (held = false));
  playButton($("c-play"), playing, (p) => (playing = p));
  $("c-form").addEventListener("submit", (e) => e.preventDefault());
  $("c-form").addEventListener("input", () => {
    show();
    stale = true;
  });
  upright.addEventListener("change", () => (stale = true));
  view.addEventListener("webglcontextrestored", () => (stale = true));
  show();
  whileVisible(view, (seconds) => {
    if (resize(view)) stale = true;
    if (resize(now)) moved = true;
    if (playing && !held) {
      at = (at + seconds / 28) % 1;
      moved = true;
    }
    if (stale) {
      weave();
      drawMap();
    }
    if (moved) drawNow();
    moved = false;
  });
});

// --- the rest of the page --------------------------------------------------------------------------------------------------------------------------
{
  const c = $("wheel").getContext("2d");
  const r = 36;
  for (let i = 0; i < 180; i++) {
    const a = (i * Math.PI) / 90;
    c.beginPath();
    c.arc(r, r, r - 7, -a - 0.03, -a + 0.03);
    c.strokeStyle = css(phaseColour(Math.cos(a), Math.sin(a)));
    c.lineWidth = 13;
    c.stroke();
  }
  const e = electron(1);
  $("n-energy").textContent = e.energy.toFixed(4);
  $("n-time").textContent = e.time.toFixed(2);
}

start();
