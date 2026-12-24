// The benchmark page: what this browser has, a live wave, and the timings and errors of every backend. The measuring itself is in
// bench.js, and the backends are in backends.js.

import { splitStep } from "../../js/qmkit-webgpu.js";
import { css, phaseColour } from "../kit/colour.js";
import { backends } from "./backends.js";
import * as qm from "../../js/qmkit.js";
import { PER_FRAME, breathe, compare, exact, fluidBox, play, slits, timeGrid, timeKernel } from "./bench.js";
import { CARE, MOST_STEPS, SIZES, fromAddress, fromFile, middle, named, toAddress, toFile, usual } from "./choice.js";
import { kernels } from "./kernels.js";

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
const ratio = (x, places = 1) => (x >= 10 ? x.toFixed(0) : x.toFixed(places));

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

/** How far its goes lie from the middle one, in percent, or "" if that is under 5. Of many only the middle half counts, because the first ones warm up. */
export function spread(goes) {
  const sorted = goes.toSorted((a, b) => a - b);
  const out = goes.length >> 2;
  const far = (50 * (sorted[goes.length - 1 - out] - sorted[out])) / middle(goes);
  return far >= 5 ? ` ± ${far.toFixed(0)}%` : "";
}

/** A chart: `rows` of { name, on: "CPU" or "GPU", goes: milliseconds or null, why: what to say where there are none, was: ms in the saved run }. */
function chart(title, rows, under = "") {
  const box = make("div", "");
  box.append(make("h3", "", title));
  if (under) box.append(make("p", "under", under));
  const top = Math.max(...rows.flatMap(({ goes, was }) => [goes ? middle(goes) : 0, was ?? 0]));
  const bar = (className, v) => {
    const i = make("i", className);
    i.style.width = `${((55 * v) / top).toFixed(2)}%`;
    return i;
  };
  for (const { name, on, goes, why, was } of rows) {
    const row = make("div", `time ${on.toLowerCase()}`);
    row.append(make("span", "name", name));
    const bars = make("span", "bars");
    const track = make("span", "track");
    if (goes) track.append(bar("", middle(goes)), make("span", "", `${ms(middle(goes))}${spread(goes)}`));
    else track.append(make("span", "why", why));
    bars.append(track);
    if (was !== undefined) {
      const old = make("span", "track was");
      old.append(bar("", was), make("span", "", `${ms(was)}${goes ? `, now × ${ratio(middle(goes) / was, 2)}` : ""}`));
      bars.append(old);
    }
    row.append(bars);
    box.append(row);
  }
  return box;
}

const missed = (why) => (why === undefined ? "not timed yet" : why);
const demosOf = ({ demos }) => DEMOS.filter(([id]) => demos.includes(id));

/** Everything that was timed, drawn again. `state` is what `begin` makes. */
function show(state) {
  const { list, rust } = state.found;
  const { choice, timed, others, errors, saved } = state;
  // A picture that was timed with another number of steps is not what these charts would call it. The run keeps it, for its report and its file.
  const same = choice.steps === state.ran.steps;
  const played = same ? state.played : new Map();
  const shown = list.filter((b) => choice.backends.includes(b.id));
  const was = (b, name) => saved?.of(b.id, name);
  $("of-demos").hidden = !choice.demos.length;
  $("of-sizes").hidden = !choice.sizes.length;
  $("of-others").hidden = !choice.others;
  $("of-errors").hidden = !choice.demos.length;
  $("demos").replaceChildren(...demosOf(choice).map(([id, title]) => chart(title, shown.map((b) => {
    const r = played.get(`${b.id} ${id}`);
    return { name: b.name, on: b.on, goes: r?.picture, why: missed(b.why ?? r?.failed), was: was(b, named.demo(id, choice.steps)) };
  }))));
  $("sizes").replaceChildren(...choice.sizes.map((n) => chart(square(n), shown.flatMap((b) => {
    const r = timed.get(`${b.id} ${n}`);
    const row = (name, goes, file) => ({ name, on: b.on, goes, why: missed(b.why ?? r?.failed), was: was(b, file) });
    if ($("steps").checked) return [row(b.name, r?.step, named.step(n))];
    return [row(b.name, same ? r?.picture : undefined, named.picture(n, choice.steps)), ...(same && r?.onCard ? [row(`${b.name}, drawn on the card`, r.onCard, named.onCard(n, choice.steps))] : [])];
  }))));
  $("others").replaceChildren(...kernels.map((k) => {
    const [js, other] = others.get(k.id) ?? [];
    const row = (id, r, why) => {
      const { name, on } = list.find((b) => b.id === id);
      return { name, on, goes: r?.goes, why, was: saved?.of(id, named.other(k.id)) };
    };
    const rows = [row("js", js, missed(js?.failed))];
    if (choice.backends.includes("wasm")) rows.push(row("wasm", other, missed(rust ? other?.failed : list.find((b) => b.id === "wasm").why)));
    return chart(k.name, rows, k.demos);
  }));
  showErrors(shown, errors, choice);
  tellSum(shown, played, demosOf(choice)[0], state.found.webgpu.soft || state.found.webgl.soft);
}

function showErrors(list, errors, choice) {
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
    const own = (id) => {
      if (!choice.demos.includes(id)) return "left out";
      const v = e[id]?.wave;
      return b.id === "js" && v === 0 ? "the reference" : v;
    };
    row.append(make("td", "", b.digits === "double" ? "double, 16 digits" : "single, 7 digits"), cell(e.exact), cell(own("slit")), cell(own("ab")), cell(own("fluid")), cell(DEMOS.map(([id]) => e[id]?.kept).filter((v) => typeof v === "number").reduce(worst, undefined)));
    return row;
  }));
}
const worst = (a, b) => (a !== undefined && Math.abs(a) > Math.abs(b) ? a : b);

// --- what it comes to -------------------------------------------------------------------------------------------------------------
/** The fastest of each kind for a picture of a demo, against what the demos start with. */
export function sumUp(list, played, demo = "slit") {
  const of = (b) => {
    const goes = played.get(`${b.id} ${demo}`)?.picture;
    return goes ? middle(goes) : null;
  };
  const now = of(list[0]);
  if (now === null) return null;
  const best = (on) => list.filter((b) => b.on === on && b.id !== "js" && of(b) !== null).toSorted((a, b) => of(a) - of(b))[0] ?? null;
  return { now, ...Object.fromEntries(["CPU", "GPU"].map((on) => [on, best(on) && { name: best(on).name, times: now / of(best(on)), picture: of(best(on)) }])) };
}

function tellSum(list, played, demo, soft) {
  const sum = demo && sumUp(list, played, demo[0]);
  $("found").hidden = !sum;
  if (!sum) {
    say("times", "?");
    say("what", "Run the benchmark to see what is fastest here.");
    return;
  }
  const title = `the ${demo[1].replace(/^[DQ]/, (c) => c.toLowerCase())} demo`;
  const against = (x) => (Math.abs(Math.log(x)) < 0.05 ? "about as fast" : x > 1 ? `${ratio(x)} times as fast` : `takes ${ratio(1 / x)} times as long`);
  const best = (id, b, none) => say(id, b ? `${b.name}: ${ms(b.picture)}, ${against(b.times)}` : none);
  say("now-of", `A picture of ${title} in JavaScript`);
  say("now", ms(sum.now));
  best("best-cpu", sum.CPU, "nothing else ran");
  best("best-gpu", sum.GPU, "no graphics card that it can use, or none was asked for");
  const first = [sum.CPU, sum.GPU].filter(Boolean).toSorted((a, b) => b.times - a.times)[0];
  if (first && first.times >= 1.05) {
    say("times", `${ratio(first.times)}×`);
    say("what", `as fast as JavaScript: a picture of ${title} by ${first.name}${soft ? ". There is no real graphics card here, so the times of WebGL 2 and WebGPU are a processor's" : ""}`);
  } else {
    say("times", ms(sum.now));
    say("what", `for a picture of ${title} in JavaScript, and nothing here is faster`);
  }
}

// --- the report and the file --------------------------------------------------------------------------------------------------------
const digits = (goes) => (goes ? middle(goes).toPrecision(3) : "none");
const power = (v) => (typeof v === "number" ? v.toExponential(1) : "none");
const deviceName = () => $("device").value.trim();

function report({ found: { list, webgpu, webgl }, ran: choice, played, timed, errors, others, stopped }) {
  const here = list.filter((b) => !b.why && choice.backends.includes(b.id));
  const by = (f) => here.map((b) => `${b.id}: ${f(b)}`);
  const demos = demosOf(choice);
  return [
    `QMKit benchmark, ${new Date().toISOString().slice(0, 10)}${deviceName() ? `, ${deviceName()}` : ""}`,
    navigator.userAgent,
    `processor threads: ${navigator.hardwareConcurrency ?? "not said"} | WebGPU: ${webgpu.name ?? "none"} | WebGL 2: ${webgl.name ?? "none"}`,
    `asked for: ${toAddress(choice) || "the usual"}${stopped ? " | stopped before the end" : ""}`,
    ...here.map((b) => `${b.id} = ${b.name}, ${b.on}, ${b.digits} precision`),
    ...(demos.length ? [
      "",
      `ms for a picture in a demo, 256 x 256, ${choice.steps} step(s) and the wave back in the page: ${demos.map(([, title]) => title).join(" | ")}`,
      ...by((b) => demos.map(([id]) => played.get(`${b.id} ${id}`)?.failed ?? digits(played.get(`${b.id} ${id}`)?.picture)).join(" | ")),
    ] : []),
    ...choice.sizes.flatMap((n) => [
      "",
      `ms at ${n} x ${n}: a step of a long run | a picture of ${choice.steps} step(s) | a picture drawn on the card`,
      ...by((b) => {
        const r = timed.get(`${b.id} ${n}`);
        return r?.failed ?? [r?.step, r?.picture, r?.onCard].map(digits).join(" | ");
      }),
    ]),
    ...(demos.length ? [
      "",
      `off by: free packet from its formula | ${demos.map(([, title]) => `${title} from js: wave | clicks | atoms gained`).join(" | ")}`,
      ...by((b) => {
        const e = errors.get(b.id) ?? {};
        return [e.exact, ...demos.flatMap(([id]) => [e[id]?.wave, e[id]?.clicks, e[id]?.kept])].map(power).join(" | ");
      }),
    ] : []),
    ...(choice.others ? [
      "",
      "ms for the calculations of the other demos: js | wasm | how far wasm is from js",
      ...kernels.map((k) => {
        const [js, rust] = others.get(k.id) ?? [];
        return `${k.name}: ${js?.failed ?? digits(js?.goes)} | ${rust?.failed ?? digits(rust?.goes)} | ${power(rust?.off)}`;
      }),
    ] : []),
    ...list.filter((b) => b.why).map((b) => `not here: ${b.name}, ${b.why}`),
  ].join("\n");
}

/** What was timed, as a file that this page and tools/bench.py read. */
function file({ found: { list, webgpu, webgl }, ran: choice, played, timed, others }) {
  const times = {};
  const keep = (id, name, goes) => goes && ((times[id] ??= {})[name] = goes);
  for (const { id } of list) {
    for (const [demo] of DEMOS) keep(id, named.demo(demo, choice.steps), played.get(`${id} ${demo}`)?.picture);
    for (const n of choice.sizes) {
      const r = timed.get(`${id} ${n}`);
      keep(id, named.step(n), r?.step);
      keep(id, named.picture(n, choice.steps), r?.picture);
      keep(id, named.onCard(n, choice.steps), r?.onCard);
    }
  }
  for (const k of kernels) (others.get(k.id) ?? []).forEach((r, i) => keep(["js", "wasm"][i], named.other(k.id), r.goes));
  const machine = { cpu: webgpu.name ?? webgl.name ?? "graphics card not named", threads: navigator.hardwareConcurrency ?? null, system: navigator.userAgent };
  return toFile({ times, list, choice, machine, device: deviceName() });
}

// --- what to run --------------------------------------------------------------------------------------------------------------------
/** The boxes and fields of the choice. `changed` hears of every change. */
function choosing(state, sizes, changed) {
  const { choice, found: { list } } = state;
  const boxes = (id, key, all) => $(id).append(...all.map(([value, words, fixed]) => {
    const label = make("label", "");
    const box = Object.assign(document.createElement("input"), { type: "checkbox", id: `${key}-${value}`, checked: choice[key].includes(value), disabled: Boolean(fixed) });
    box.addEventListener("change", () => {
      choice[key] = all.map(([v]) => v).filter((v) => (v === value ? box.checked : choice[key].includes(v)));
      changed();
    });
    label.append(box, make("span", "", words));
    return label;
  }));
  boxes("pick-backends", "backends", list.map((b) => [b.id, b.id === "js" ? `${b.name}, always, as the reference` : b.why ? `${b.name}, which is not here` : b.name, b.id === "js"]));
  boxes("pick-demos", "demos", DEMOS.map(([id, title]) => [id, title]));
  boxes("pick-sizes", "sizes", sizes.map((n) => [n, n === 2048 ? `${square(n)}, about 2 GB of memory` : square(n)]));
  $("others-too").checked = choice.others;
  $("others-too").addEventListener("change", () => {
    choice.others = $("others-too").checked;
    changed();
  });
  $("each").value = String(choice.steps);
  $("each").addEventListener("change", () => {
    const steps = Math.round(Number($("each").value));
    choice.steps = Math.min(Math.max(steps || usual().steps, 1), MOST_STEPS);
    $("each").value = String(choice.steps);
    changed();
  });
  for (const id of Object.keys(CARE)) {
    $(id).checked = choice.care === id;
    $(id).addEventListener("change", () => {
      choice.care = id;
      changed();
    });
  }
}

// --- running it --------------------------------------------------------------------------------------------------------------------
async function run(state, care, short) {
  const { found, choice, played, timed, errors, others } = state;
  const { list } = found;
  const here = list.filter((b) => !b.why && choice.backends.includes(b.id));
  for (const m of [played, timed, errors, others]) m.clear();
  const stop = new AbortController();
  const { signal } = stop;
  const { steps: each } = choice;
  busy = true;
  state.ran = structuredClone(choice);
  state.stopped = false;
  state.stop = () => stop.abort();
  const button = $("go");
  button.disabled = $("choose").disabled = $("load").disabled = true;
  $("stop").hidden = false;
  $("out").hidden = true;
  const failed = (e) => {
    signal.throwIfAborted();
    return { failed: `could not run: ${e.message}` };
  };
  show(state);
  try {
    for (const [id, title, made] of demosOf(choice)) {
      const demo = { ...made(), ...short };
      let right = null;
      for (const b of here) {
        const words = (share) => (button.textContent = `${title}, ${b.name}, ${Math.round(100 * share)}%`);
        words(0);
        await breathe();
        signal.throwIfAborted();
        const r = await play(b, demo, words, { each, signal }).catch(failed);
        played.set(`${b.id} ${id}`, r);
        if (!errors.has(b.id)) errors.set(b.id, { exact: await exact(b).catch(() => "could not run") });
        if (!right && !r.failed) right = r;
        errors.get(b.id)[id] = r.failed ? { wave: r.failed } : compare(demo, right, r);
        show(state);
      }
    }
    for (const n of choice.sizes) {
      for (const b of here) {
        button.textContent = `${square(n)}, ${b.name}`;
        await breathe();
        signal.throwIfAborted();
        timed.set(`${b.id} ${n}`, await timeGrid(b, n, { each, signal, ...care }).catch(failed));
        show(state);
      }
    }
    for (const k of choice.others ? kernels : []) {
      button.textContent = k.name;
      await breathe();
      others.set(k.id, await timeKernel(k, found.rust && choice.backends.includes("wasm") ? [qm, found.rust] : [qm], { signal, ...care }));
      show(state);
    }
  } catch (e) {
    if (!signal.aborted) throw e;
    state.stopped = true;
  } finally {
    busy = false;
    button.disabled = $("choose").disabled = $("load").disabled = false;
    button.textContent = "Run it again";
    $("stop").hidden = true;
  }
  say("text", report(state));
  $("out").hidden = false;
}

/** Starts the page, and gives back what it found. `search` is the address's choice. `sizes`, `go`, the least time in ms that a timing lasts, `short`,
 *  what to change in the demos, and `files`, the way to the WebAssembly, are for the tests. */
export async function begin({ gpu = navigator.gpu, canvas = document.createElement("canvas"), files, search = globalThis.location?.search ?? "", sizes, go, short } = {}) {
  const choice = fromAddress(search);
  if (sizes) choice.sizes = [...sizes];
  const state = { choice, ran: choice, played: new Map(), timed: new Map(), errors: new Map(), others: new Map(), saved: null, stopped: false, stop: () => {}, found: null };
  const copy = (words, id) => navigator.clipboard.writeText(words).then(() => say(id, "Copied.")).catch(() => say(id, "This browser does not let the page copy."));
  $("copy").addEventListener("click", () => copy($("text").textContent, "said"));
  state.found = await backends({ gpu, canvas, files });
  const { found } = state;
  look(found);
  const link = () => `${location.origin ?? ""}${location.pathname ?? ""}${toAddress(choice)}`;
  choosing(state, sizes ?? SIZES, () => {
    globalThis.history?.replaceState(null, "", link());
    say("linked", "");
    $("go").disabled = !(choice.demos.length || choice.sizes.length || choice.others);
    show(state);
  });
  show(state);
  $("link").addEventListener("click", () => copy(link(), "linked"));
  for (const id of ["steps", "pictures"]) $(id).addEventListener("change", () => show(state));
  $("device").addEventListener("input", () => say("text", report(state)));
  $("save").addEventListener("click", () => {
    const url = URL.createObjectURL(new Blob([JSON.stringify(file(state), null, 1)], { type: "application/json" }));
    Object.assign(document.createElement("a"), { href: url, download: `qmkit-benchmark-${new Date().toISOString().slice(0, 10)}.json` }).click();
    setTimeout(() => URL.revokeObjectURL(url), 10000);
  });
  $("load").addEventListener("change", async () => {
    const [chosen] = $("load").files;
    if (!chosen) return;
    try {
      state.saved = fromFile(await chosen.text());
      say("beside", `The thin bars are from ${state.saved.from}.`);
    } catch (e) {
      state.saved = null;
      say("beside", `Not read: ${e.message}.`);
    }
    $("alone").hidden = !state.saved;
    show(state);
  });
  $("alone").addEventListener("click", () => {
    state.saved = null;
    $("load").value = "";
    $("alone").hidden = true;
    say("beside", "");
    show(state);
  });
  $("stop").addEventListener("click", () => {
    $("go").textContent = "Stopping";
    state.stop();
  });
  $("go").addEventListener("click", () => run(state, { ...CARE[choice.care], ...(go && { go }) }, short));
  $("go").disabled = !(choice.demos.length || choice.sizes.length || choice.others);
  await live(found.device).catch(() => {}); // the device is gone, and the page says so
  return found;
}
