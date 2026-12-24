// The benchmark page: what this browser has, a live wave, and the timings and errors of every backend. The measuring itself is in
// bench.js, and the backends are in backends.js.

import { splitStep } from "../../js/qmkit-webgpu.js";
import { css, phaseColour } from "../kit/colour.js";
import { backends } from "./backends.js";
import * as qm from "../../js/qmkit.js";
import { PER_FRAME, breathe, compare, exact, fluidBox, play, slits, timeGrid, timeKernel } from "./bench.js";
import { kernels } from "./kernels.js";

const SIZES = [128, 256, 512, 1024];
const LARGE = 2048;
const DEMOS = [["slit", "Double slit", () => slits()], ["ab", "Aharonov–Bohm", () => slits(0.5)], ["fluid", "Quantum fluid", () => fluidBox()]];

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

async function live(device) {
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
function look({ list, device, webgpu, webgl }) {
  const missing = (id) => list.find((b) => b.id === id).why;
  const card = ({ name, soft }, id) => missing(id) ?? (soft ? `yes, but on a stand-in in software: ${name}` : `yes: ${name}`);
  say("webgpu", card(webgpu, "webgpu"));
  say("webgl", card(webgl, "webgl"));
  say("wasm", missing("kept") ?? (missing("simd") ? `yes. SIMD: ${missing("simd")}` : "yes, with SIMD"));
  say("cores", navigator.hardwareConcurrency ? `${navigator.hardwareConcurrency}, of which one is used` : "it does not say");
  device?.lost.then((l) => say("webgpu", `stopped: ${l.message || l.reason}. Reload the page to go on`));
}

// --- bars -----------------------------------------------------------------------------------------------------------------------
const make = (tag, className, words = "") => Object.assign(document.createElement(tag), { className, textContent: words });

/** A chart: `rows` of [name, "CPU" or "GPU", milliseconds or null, what to say where there is none]. */
function chart(title, rows, under = "") {
  const box = make("div", "");
  box.append(make("h3", "", title));
  if (under) box.append(make("p", "under", under));
  const top = Math.max(...rows.map(([, , v]) => v ?? 0));
  for (const [name, on, v, why] of rows) {
    const row = make("div", `time ${on.toLowerCase()}`);
    row.append(make("span", "name", name));
    const track = make("span", "track");
    if (v !== null) {
      const bar = make("i", "");
      bar.style.width = `${((70 * v) / top).toFixed(2)}%`;
      track.append(bar);
    }
    track.append(make("span", v === null ? "why" : "", v === null ? why : ms(v)));
    row.append(track);
    box.append(row);
  }
  return box;
}

const missed = (why) => (why === undefined ? "not timed yet" : why);

function showDemos(list, played) {
  $("demos").replaceChildren(...DEMOS.map(([id, title]) => chart(title, list.map((b) => {
    const r = played.get(`${b.id} ${id}`);
    return [b.name, b.on, r?.picture ?? null, missed(b.why ?? r?.failed)];
  }))));
}

function showSizes(list, sizes, timed, kind) {
  $("sizes").replaceChildren(...sizes.map((n) => chart(square(n), list.flatMap((b) => {
    const r = timed.get(`${b.id} ${n}`);
    const row = (name, v) => [name, b.on, v ?? null, missed(b.why ?? r?.failed)];
    if (kind === "step") return [row(b.name, r?.step)];
    return [row(b.name, r?.picture), ...(r?.onCard ? [row(`${b.name}, drawn on the card`, r.onCard)] : [])];
  }))));
}

function showOthers({ list, rust }, others) {
  const why = list.find((b) => b.id === "wasm").why;
  $("others").replaceChildren(...kernels.map((k) => {
    const [js, other] = others.get(k.id) ?? [];
    return chart(k.name, [
      ["JavaScript", "CPU", js?.ms ?? null, missed(js?.failed)],
      ["Rust, library", "CPU", other?.ms ?? null, missed(rust ? other?.failed : why)],
    ], k.demos);
  }));
}

function showErrors(list, errors) {
  const cell = (v) => make("td", "", v === undefined ? "not run yet" : typeof v === "number" ? small(v) : v);
  $("errors").replaceChildren(...list.map((b) => {
    const row = make("tr", "");
    row.append(make("th", "", b.name));
    if (b.why) {
      const all = make("td", "why", b.why);
      all.colSpan = 6;
      row.append(all);
      return row;
    }
    const e = errors.get(b.id) ?? {};
    const own = (v) => (b.id === "js" && v === 0 ? "the reference" : v);
    row.append(make("td", "", b.digits === "double" ? "double, 16 digits" : "single, 7 digits"), cell(e.exact), cell(own(e.slit?.wave)), cell(own(e.ab?.wave)), cell(own(e.fluid?.wave)), cell(DEMOS.map(([id]) => e[id]?.kept).filter((v) => typeof v === "number").reduce(worst, undefined)));
    return row;
  }));
}
const worst = (a, b) => (a !== undefined && Math.abs(a) > Math.abs(b) ? a : b);

// --- what it comes to -------------------------------------------------------------------------------------------------------------
/** The fastest of each kind for a picture of the double slit demo, against what the demos start with. */
export function sumUp(list, played) {
  const of = (b) => played.get(`${b.id} slit`)?.picture ?? null;
  const now = of(list[0]);
  if (now === null) return null;
  const best = (on) => list.filter((b) => b.on === on && b.id !== "js" && of(b) !== null).toSorted((a, b) => of(a) - of(b))[0] ?? null;
  return { now, ...Object.fromEntries(["CPU", "GPU"].map((on) => [on, best(on) && { name: best(on).name, times: now / of(best(on)), picture: of(best(on)) }])) };
}

function tellSum(list, played, soft) {
  const sum = sumUp(list, played);
  if (!sum) return;
  const against = (x) => (Math.abs(Math.log(x)) < 0.05 ? "about as fast" : x > 1 ? `${ratio(x)} times as fast` : `takes ${ratio(1 / x)} times as long`);
  const best = (id, b, none) => say(id, b ? `${b.name}: ${ms(b.picture)}, ${against(b.times)}` : none);
  say("now", ms(sum.now));
  best("best-cpu", sum.CPU, "nothing else ran");
  best("best-gpu", sum.GPU, "no graphics card that it can use");
  const first = [sum.CPU, sum.GPU].filter(Boolean).toSorted((a, b) => b.times - a.times)[0];
  if (first && first.times >= 1.05) {
    say("times", `${ratio(first.times)}×`);
    say("what", `as fast as now: a picture of the double slit demo by ${first.name}${soft ? ". There is no real graphics card here, so the times of WebGL 2 and WebGPU are a processor's" : ""}`);
  } else {
    say("times", ms(sum.now));
    say("what", "for a picture of the double slit demo in JavaScript, and nothing here is faster");
  }
  $("found").hidden = false;
}

const digits = (v) => (typeof v === "number" ? v.toPrecision(3) : "none");
const power = (v) => (typeof v === "number" ? v.toExponential(1) : "none");
const report = ({ list, webgpu, webgl }, sizes, { played, timed, errors, others }) => {
  const here = list.filter((b) => !b.why);
  const by = (f) => here.map((b) => `${b.id}: ${f(b)}`);
  return [
    `QMKit benchmark, ${new Date().toISOString().slice(0, 10)}${$("device").value.trim() ? `, ${$("device").value.trim()}` : ""}`,
    navigator.userAgent,
    `processor threads: ${navigator.hardwareConcurrency ?? "not said"} | WebGPU: ${webgpu.name ?? "none"} | WebGL 2: ${webgl.name ?? "none"}`,
    ...here.map((b) => `${b.id} = ${b.name}, ${b.on}, ${b.digits} precision`),
    "",
    "ms for a picture in a demo, 256 x 256, two steps and the wave back in the page: double slit | Aharonov-Bohm | quantum fluid, with a look of its loop",
    ...by((b) => DEMOS.map(([id]) => played.get(`${b.id} ${id}`)?.failed ?? digits(played.get(`${b.id} ${id}`)?.picture)).join(" | ")),
    ...sizes.flatMap((n) => [
      "",
      `ms at ${n} x ${n}: a step of a long run | a picture | a picture drawn on the card`,
      ...by((b) => {
        const r = timed.get(`${b.id} ${n}`);
        return r?.failed ?? [r?.step, r?.picture, r?.onCard].map(digits).join(" | ");
      }),
    ]),
    "",
    "off by: free packet from its formula | double slit from js: wave | clicks | probability gained | Aharonov-Bohm from js: wave | clicks | probability gained | quantum fluid from js: wave | atoms gained",
    ...by((b) => {
      const e = errors.get(b.id) ?? {};
      return [e.exact, ...["slit", "ab"].flatMap((id) => [e[id]?.wave, e[id]?.clicks, e[id]?.kept]), e.fluid?.wave, e.fluid?.kept].map(power).join(" | ");
    }),
    "",
    "ms for the calculations of the other demos: js | wasm | how far wasm is from js",
    ...kernels.map((k) => {
      const [js, rust] = others.get(k.id) ?? [];
      return `${k.name}: ${js?.failed ?? digits(js?.ms)} | ${rust?.failed ?? digits(rust?.ms)} | ${power(rust?.off)}`;
    }),
    ...list.filter((b) => b.why).map((b) => `not here: ${b.name}, ${b.why}`),
  ].join("\n");
};

// --- running it --------------------------------------------------------------------------------------------------------------------
async function run(found, state, sizes, go, short) {
  const { list } = found;
  const here = list.filter((b) => !b.why);
  const { played, timed, errors, others } = state;
  for (const m of [played, timed, errors, others]) m.clear();
  busy = true;
  const button = $("go");
  button.disabled = true;
  $("out").hidden = true;
  const failed = (e) => ({ failed: `could not run: ${e.message}` });
  const kind = () => ($("steps").checked ? "step" : "picture");
  const show = () => {
    showDemos(list, played);
    showSizes(list, sizes, timed, kind());
    showOthers(found, others);
    showErrors(list, errors);
  };
  state.show = show;
  show();
  try {
    for (const [id, title, made] of DEMOS) {
      const demo = { ...made(), ...short };
      let right = null;
      for (const b of here) {
        const words = (share) => (button.textContent = `${title}, ${b.name}, ${Math.round(100 * share)}%`);
        words(0);
        await breathe();
        const r = await play(b, demo, words).catch(failed);
        played.set(`${b.id} ${id}`, r);
        if (!errors.has(b.id)) errors.set(b.id, { exact: await exact(b).catch(() => "could not run") });
        right ??= r;
        errors.get(b.id)[id] = r.failed ? { wave: r.failed } : compare(demo, right, r);
        show();
        tellSum(list, played, found.webgpu.soft || found.webgl.soft);
      }
    }
    for (const n of sizes) {
      for (const b of here) {
        button.textContent = `${square(n)}, ${b.name}`;
        await breathe();
        timed.set(`${b.id} ${n}`, await timeGrid(b, n, { go }).catch(failed));
        show();
      }
    }
    for (const k of kernels) {
      button.textContent = k.name;
      await breathe();
      others.set(k.id, await timeKernel(k, found.rust ? [qm, found.rust] : [qm], { go }));
      show();
    }
  } finally {
    busy = false;
    button.disabled = false;
    button.textContent = "Run it again";
  }
  const write = () => say("text", report(found, sizes, state));
  state.write = write;
  write();
  $("out").hidden = false;
}

/** Starts the page, and gives back what it found. `sizes`, `go`, the least time in ms that a timing lasts, `short`, what to change in the
 *  demos, and `files`, the way to the WebAssembly, are for the tests. */
export async function begin({ gpu = navigator.gpu, canvas = document.createElement("canvas"), files, sizes = SIZES, go, short } = {}) {
  const state = { played: new Map(), timed: new Map(), errors: new Map(), others: new Map(), show: null, write: null };
  $("copy").addEventListener("click", () => navigator.clipboard.writeText($("text").textContent)
    .then(() => say("said", "Copied."))
    .catch(() => say("said", "Select the text and copy it by hand.")));
  const found = await backends({ gpu, canvas, files });
  look(found);
  const { list } = found;
  state.show = () => {
    showDemos(list, state.played);
    showSizes(list, sizes, state.timed, $("steps").checked ? "step" : "picture");
    showOthers(found, state.others);
    showErrors(list, state.errors);
  };
  state.show();
  for (const id of ["steps", "pictures"]) $(id).addEventListener("change", () => state.show());
  $("device").addEventListener("input", () => state.write?.());
  $("go").addEventListener("click", () => run(found, state, $("large").checked ? [...sizes, LARGE] : sizes, go, short));
  $("go").disabled = false;
  await live(found.device).catch(() => {}); // the device is gone, and the page says so
  return found;
}
