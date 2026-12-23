// The timing page: a live wave from the GPU, the timings, and the comparison. The measuring itself is in bench.js.

import { phaseColour, css } from "../../demos/kit/colour.js";
import { PER_FRAME, breathe, compare, slits, timeGrid } from "./bench.js";
import { gpuDevice, splitStep } from "../../js/qmkit-webgpu.js";

const $ = (id) => document.getElementById(id);
const SIZES = [128, 256, 512, 1024, 2048];
const results = [];
let busy = false;

const ms = (v) => (v >= 100 ? v.toFixed(0) : v >= 10 ? v.toFixed(1) : v >= 0.1 ? v.toFixed(2) : v.toFixed(3)) + " ms";
const times = (v) => (v >= 10 ? v.toFixed(0) : v.toFixed(1));
const small = (v) => {
  if (v === 0) return "0";
  const e = Math.floor(Math.log10(Math.abs(v)));
  const up = [...String(e)].map((c) => (c === "-" ? "⁻" : "⁰¹²³⁴⁵⁶⁷⁸⁹"[c])).join("");
  return `${v < 0 ? "−" : ""}${(Math.abs(v) / 10 ** e).toFixed(1)} × 10${up}`;
};

// --- the live wave --------------------------------------------------------------------------------------------------------
const HUES = Array.from({ length: 256 }, (_, h) => css(phaseColour(Math.cos((h * Math.PI) / 128), Math.sin((h * Math.PI) / 128))).match(/\d+/g).map(Number));

function painter(canvas, { options: { grid, V }, peak }) {
  const { width, height } = canvas;
  const c = canvas.getContext("2d");
  const image = c.createImageData(width, height);
  const j0 = (grid.ny - height) >> 1;
  const wall = V.map((v) => Math.min(v / 80, 1) * 95);
  return (data) => {
    for (let r = 0, o = 0; r < height; r++) {
      const j = j0 + height - 1 - r;
      for (let i = 0; i < width; i++, o += 4) {
        const q = i * grid.ny + j;
        const [re, im] = [data[2 * q], data[2 * q + 1]];
        const light = Math.min(1.5 * (Math.hypot(re, im) / peak) ** 0.8, 1);
        const hue = HUES[Math.round((Math.atan2(im, re) * 128) / Math.PI) & 255];
        for (let k = 0; k < 3; k++) image.data[o + k] = Math.min(hue[k] * light + wall[q], 255);
        image.data[o + 3] = 255;
      }
    }
    c.putImageData(image, 0, 0);
  };
}

async function show(device) {
  const s = slits();
  const paint = painter($("wave"), s);
  const g = await splitStep(s.options, { device });
  const still = matchMedia("(prefers-reduced-motion: reduce)").matches;
  const draw = async () => paint(await g.interleaved());
  g.load(s.psi);
  if (still) {
    g.run(Math.round(0.55 * s.steps));
    return draw();
  }
  let at = 0;
  const frame = async () => {
    if (!busy && !document.hidden) {
      if (at >= s.steps) {
        g.load(s.psi);
        at = 0;
      }
      g.run(PER_FRAME);
      at += PER_FRAME;
      await draw();
    }
    requestAnimationFrame(frame);
  };
  await frame();
}

// --- the timings ------------------------------------------------------------------------------------------------------------
function rows() {
  $("rows").replaceChildren(...SIZES.map((n) => {
    const row = document.createElement("div");
    row.className = "row";
    const name = document.createElement("b");
    name.textContent = `${n} × ${n}`;
    const bars = document.createElement("div");
    const r = results.find((v) => v.n === n);
    const line = (kind, share, words) => {
      const el = document.createElement("div");
      el.className = `bar ${kind}`;
      if (share !== null) el.append(Object.assign(document.createElement("i"), { style: `width:${(60 * share).toFixed(2)}%` }));
      el.append(words);
      bars.append(el);
    };
    if (!r) line("", null, "not timed yet");
    else if (r.failed) line("", null, r.failed);
    else {
      const top = Math.max(r.js, r.gpu);
      line("js", r.js / top, `${ms(r.js)} JavaScript`);
      line("gpu", r.gpu / top, `${ms(r.gpu)} GPU`);
      line("", null, `A frame: ${ms(PER_FRAME * r.js)} JavaScript, ${ms(r.frame)} GPU`);
    }
    row.append(name, bars);
    return row;
  }));
}

function headline(soft) {
  const good = results.filter((r) => !r.failed);
  if (!good.length) return;
  const big = good.at(-1);
  const x = big.js / big.gpu;
  const it = soft ? "the software GPU" : "your GPU";
  $("headline").textContent = x >= 1
    ? `At ${big.n} × ${big.n} ${it} takes a step ${times(x)} times as fast as JavaScript.`
    : `At ${big.n} × ${big.n} JavaScript is still ${times(1 / x)} times as fast as ${it}.`;
  $("key").hidden = false;
}

async function run(device, who, soft) {
  busy = true;
  results.length = 0;
  $("go").disabled = true;
  $("out").hidden = true;
  rows();
  const runs = {};
  try {
    await breathe();
    for (const n of SIZES) {
      $("go").textContent = `Timing ${n} × ${n}…`;
      await breathe();
      try {
        results.push(await timeGrid(device, n));
      } catch (e) {
        results.push({ n, failed: `could not run: ${e.message}` });
      }
      rows();
      headline(soft);
    }
    for (const [flux, column] of [[null, "slit"], [0.5, "ab"]]) {
      const c = await compare(device, flux, (share) => ($("go").textContent = `Comparing ${column === "ab" ? "2" : "1"} of 2, ${Math.round(100 * share)}%`));
      runs[column] = c;
      $(`${column}-far`).textContent = small(c.wave);
      $(`${column}-clicks`).textContent = small(c.clicks);
      $(`${column}-kept`).textContent = small(c.kept.gpu);
      $(`${column}-js`).textContent = small(c.kept.js);
    }
  } finally {
    busy = false;
    $("go").disabled = false;
    $("go").textContent = "Time it again";
  }
  $("text").textContent = [
    `QMKit WebGPU timing, js/qmkit-webgpu.js, on ${who}`,
    navigator.userAgent,
    "grid: ms per step in JavaScript | on the GPU | ms per frame of 2 steps read back from the GPU",
    ...results.map((r) => `${r.n}: ${r.failed ?? [r.js, r.gpu, r.frame].map((v) => v.toPrecision(3)).join(" | ")}`),
    ...[["double slit", runs.slit], ["Aharonov-Bohm", runs.ab]].map(([name, c]) => `${name}, ${c.steps} steps: wave off by ${c.wave.toExponential(1)}, clicks by ${c.clicks.toExponential(1)}, probability ${c.kept.gpu.toExponential(1)} (JavaScript ${c.kept.js.toExponential(1)})`),
  ].join("\n");
  $("out").hidden = false;
}

function passOn() {
  $("copy").onclick = () => navigator.clipboard.writeText($("text").textContent)
    .then(() => ($("said").textContent = "Copied."))
    .catch(() => ($("said").textContent = "Select the text and copy it by hand."));
  globalThis.claude?.use("room").then(async (room) => {
    const can = await room?.canSendToClaudeSession?.().catch(() => "off");
    $("send").hidden = can !== "available";
    const deliver = "userActivation" in MessageEvent.prototype ? "send" : "stage";
    $("send").onclick = () => {
      $("said").textContent = "";
      room.sendToClaudeSession({ timing: $("text").textContent }, { deliver })
        .then(() => ($("said").textContent = "Check the channel."))
        .catch(() => ($("said").textContent = "This may not have reached Claude."));
    };
  });
}

async function begin() {
  rows();
  passOn();
  let found = null;
  let why = "This browser has no WebGPU here. It needs a current Chrome, Edge or Safari 26, and an address that starts with https:// or http://localhost.";
  try {
    if (navigator.gpu) why = "This browser has WebGPU, but found no GPU it can use.";
    found = await gpuDevice();
  } catch (e) {
    why = `WebGPU would not start: ${e.message}`;
  }
  if (!found) {
    $("who").textContent = why;
    return;
  }
  const device = found;
  const { vendor, architecture, description, isFallbackAdapter } = device.adapterInfo ?? {};
  const who = [description || vendor, architecture].filter(Boolean).join(", ") || "a GPU that does not give its name";
  const soft = isFallbackAdapter || /swiftshader|llvmpipe|basic render/i.test(who);
  $("who").textContent = `Running on ${who}.${soft ? " That is software, not a real GPU, so its times say nothing about one." : ""}`;
  device.lost.then((l) => ($("who").textContent = `The GPU stopped: ${l.message || l.reason}. Reload the page to go on.`));
  device.onuncapturederror = (e) => ($("who").textContent = `The GPU reported an error: ${e.error.message}`);
  $("go").onclick = () => run(device, who, soft);
  $("go").disabled = false;
  await show(device);
}
begin();
