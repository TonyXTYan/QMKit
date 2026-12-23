// The page "GPU check": what WebGPU gives here, a live wave, the timings and the comparison. The measuring itself is in bench.js.

import { gpuDevice, splitStep } from "../qmkit-webgpu.js?v=a605257e84";
import { css, phaseColour } from "../kit/colour.js?v=a605257e84";
import { PER_FRAME, breathe, compare, slits, timeGrid } from "./bench.js?v=a605257e84";

const SIZES = [128, 256, 512, 1024];
const LARGE = 2048;
const FRAME = 1000 / 60;
/** How far apart two waves may be and still count as the same: a tenth of what the time step itself costs. */
export const SAME = 5e-4;

const $ = (id) => document.getElementById(id);
const say = (id, words) => ($(id).textContent = words);
const square = (n) => `${n} × ${n}`;
export const ms = (v) => `${v >= 100 ? v.toFixed(0) : v >= 10 ? v.toFixed(1) : v >= 0.1 ? v.toFixed(2) : v.toPrecision(2)} ms`;
export const small = (v) => {
  if (v === 0) return "0";
  let [digits, power] = Math.abs(v).toExponential(1).split("e");
  power = String(Number(power));
  return `${v < 0 ? "−" : ""}${digits} × 10${[...power].map((c) => (c === "-" ? "⁻" : "⁰¹²³⁴⁵⁶⁷⁸⁹"[c])).join("")}`;
};
const ratio = (x) => (x >= 10 ? x.toFixed(0) : x.toFixed(1));

let busy = false;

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

async function play(device) {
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

// --- what there is ------------------------------------------------------------------------------------------------------------
/** The largest square grid within a device's limits: a line has to fit in workgroup memory, the grid in a buffer, and a side is a power of 2. */
export const largest = ({ maxComputeWorkgroupStorageSize: line, maxStorageBufferBindingSize: whole, maxBufferSize }) =>
  2 ** Math.floor(Math.log2(Math.min(line / 8, Math.sqrt(Math.min(whole, maxBufferSize) / 16))));

/** The device, or null, and what the page says of it. */
async function look(gpu) {
  let device = null;
  let why = "not in this browser, or not at an address without https";
  try {
    if (gpu) why = "in this browser, but it finds no graphics card it can use";
    device = await gpuDevice(gpu);
  } catch (e) {
    why = `would not start: ${e.message}`;
  }
  if (!device) {
    say("webgpu", why);
    say("card", "not known");
    say("most", "any, in JavaScript");
    say("uses", "in JavaScript");
    $("compared").hidden = true;
    return { device, name: `none: WebGPU ${why}`, soft: false };
  }
  const { vendor, architecture, description, isFallbackAdapter } = device.adapterInfo ?? {};
  const name = [...new Set([description || vendor, architecture])].filter(Boolean).join(", ") || "does not say its name";
  const soft = Boolean(isFallbackAdapter) || /swiftshader|llvmpipe|basic render/i.test(name);
  say("webgpu", "yes");
  say("card", soft ? `${name}: a stand-in in software` : name);
  say("most", square(largest(device.limits)));
  say("uses", "on the graphics card, where a page asks for it");
  device.lost.then((l) => {
    say("webgpu", `stopped: ${l.message || l.reason}. Reload the page to go on`);
    say("uses", "in JavaScript");
  });
  return { device, name, soft };
}

// --- the timings --------------------------------------------------------------------------------------------------------------
const make = (tag, className, words = "") => Object.assign(document.createElement(tag), { className, textContent: words });

function show(sizes, results) {
  $("sizes").replaceChildren(...sizes.map((n) => {
    const box = make("div", "");
    box.append(make("h3", "", square(n)));
    const line = (kind, share, words) => {
      const row = make("div", `time ${kind}`);
      if (share !== null) {
        const bar = make("i", "");
        bar.style.width = `${(55 * share).toFixed(2)}%`;
        row.append(bar);
      }
      row.append(make("span", "", words));
      box.append(row);
    };
    const r = results.find((v) => v.n === n);
    if (!r) line("", null, "not timed yet");
    else if (r.failed) line("", null, `could not run: ${r.failed}`);
    else {
      const top = Math.max(r.js, r.gpu ?? 0);
      line("js", r.js / top, `${ms(r.js)} JavaScript`);
      if (r.gpu !== null) line("gpu", r.gpu / top, `${ms(r.gpu)} GPU`);
      line("", null, `A picture: ${ms(PER_FRAME * r.js)} JavaScript${r.gpu === null ? "" : `, ${ms(r.frame)} GPU`}`);
    }
    return box;
  }));
}

function sumUp(results, soft) {
  const good = results.filter((r) => !r.failed);
  const last = good.at(-1);
  if (!last) return;
  const gpu = soft ? "the stand-in for a graphics card" : "your graphics card";
  if (last.gpu === null) {
    say("times", ms(last.js));
    say("what", `for a step at ${square(last.n)} in JavaScript`);
  } else {
    const x = last.js / last.gpu;
    say("times", `${ratio(Math.max(x, 1 / x))}×`);
    say("what", x >= 1 ? `as fast as JavaScript on ${gpu}, for a step at ${square(last.n)}` : `as fast in JavaScript as on ${gpu}, for a step at ${square(last.n)}`);
  }
  const live = (time) => {
    const n = good.filter((r) => time(r) !== null && time(r) <= FRAME).at(-1)?.n;
    return n ? `${square(n)}${n === last.n ? " or more" : ""}` : `below ${square(good[0].n)}`;
  };
  say("live-js", live((r) => PER_FRAME * r.js));
  say("live-gpu", last.gpu === null ? "no graphics card" : live((r) => r.frame));
  $("found").hidden = false;
}

const report = ({ name, results, runs }) => [
  `QMKit GPU check, ${new Date().toISOString().slice(0, 10)}`,
  `graphics card: ${name}`,
  navigator.userAgent,
  "grid: ms for a step in JavaScript | on the GPU | for two steps with the wave copied back",
  ...results.map((r) => `${r.n}: ${r.failed ?? [r.js, r.gpu, r.frame].map((v) => v?.toPrecision(3) ?? "none").join(" | ")}`),
  ...runs.map(([title, c]) => (c.failed ? `${title}: ${c.failed}`
    : `${title}, ${c.steps} steps: wave off by ${c.wave.toExponential(1)}, clicks by ${c.clicks.toExponential(1)}, probability ${c.kept.gpu.toExponential(1)} (JavaScript ${c.kept.js.toExponential(1)})`)),
].join("\n");

async function check({ device, name, soft }, sizes, go) {
  busy = true;
  const [results, runs] = [[], []];
  const button = $("go");
  button.disabled = true;
  $("out").hidden = true;
  show(sizes, results);
  try {
    for (const n of sizes) {
      button.textContent = `Timing ${square(n)}`;
      await breathe();
      results.push(await timeGrid(device, n, { go }).catch((e) => ({ n, failed: e.message })));
      show(sizes, results);
      sumUp(results, soft);
    }
    if (device) {
      for (const [flux, column, title] of [[null, "slit", "double slit"], [0.5, "ab", "Aharonov-Bohm"]]) {
        const c = await compare(device, flux, (share) => (button.textContent = `Comparing the ${title}, ${Math.round(100 * share)}%`)).catch((e) => ({ failed: e.message }));
        runs.push([title, c]);
        for (const [end, v] of [["far", c.wave], ["clicks", c.clicks], ["kept", c.kept?.gpu], ["js", c.kept?.js]]) say(`${column}-${end}`, c.failed ? "could not run" : small(v));
      }
      const worst = Math.max(...runs.map(([, c]) => c.wave ?? Infinity));
      say("same", worst <= SAME ? `yes, to ${small(worst)}` : Number.isFinite(worst) ? `no, off by ${small(worst)}` : "could not compare");
    } else say("same", "nothing to compare");
  } finally {
    busy = false;
    button.disabled = false;
    button.textContent = "Run it again";
  }
  say("text", report({ name, results, runs }));
  $("out").hidden = false;
}

/** Starts the page, and gives back the device. `sizes` and `go`, the least time in ms that a timing lasts, are for the tests. */
export async function begin({ gpu = navigator.gpu, sizes = SIZES, go } = {}) {
  show(sizes, []);
  $("copy").addEventListener("click", () => navigator.clipboard.writeText($("text").textContent)
    .then(() => say("said", "Copied."))
    .catch(() => say("said", "Select the text and copy it by hand.")));
  const found = await look(gpu);
  $("go").addEventListener("click", () => check(found, $("large").checked ? [...sizes, LARGE] : sizes, go));
  $("go").disabled = false;
  await play(found.device).catch(() => {}); // the device is gone, and the page says so
  return found.device;
}
