// Light brighter than white, demos/kit/glow.js, on a made-up WebGPU: when there is such a layer, when it goes, and what the laser lab puts on it. What it looks like only a screen can tell.
//
//     node --test tests/js/glow.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse } from "./page.mjs";
import { defaults } from "../../demos/kit/define.js";
import { WHY, glowing } from "../../demos/kit/glow.js";
import { STEPS, coded, ramp } from "../../demos/gpu/ramp.js";
import { themes } from "../../demos/kit/style.js";
import { find } from "../../demos/all.js";

globalThis.GPUTextureUsage = { TEXTURE_BINDING: 1, COPY_DST: 2, RENDER_ATTACHMENT: 4 };
/** A device that writes down what it is asked for. With `mode` null the browser does not know of brighter tones. */
function made({ mode = "extended", bright = true, adapter = true } = {}) {
  const did = { drawn: 0, copied: [], textures: 0, destroyed: 0, configured: null };
  let lose;
  const device = {
    lost: new Promise((go) => (lose = go)), destroy: () => did.destroyed++,
    createShaderModule: ({ code }) => ({ code }), createRenderPipeline: () => ({ getBindGroupLayout: () => ({}) }), createBindGroup: () => ({}),
    createTexture: () => (did.textures++, { createView: () => ({}), destroy() {} }),
    createCommandEncoder: () => ({ beginRenderPass: () => ({ setPipeline() {}, setBindGroup() {}, draw: () => did.drawn++, end() {} }), finish: () => ({}) }),
    queue: { copyExternalImageToTexture: ({ source }, to, size) => did.copied.push([source, size]), submit() {} },
  };
  const make = document.createElement;
  document.createElement = (tag) => {
    const it = make(tag), usual = it.getContext?.bind(it);
    it.getContext = (kind) => kind !== "webgpu" ? usual(kind) : {
      configure: (how) => (did.configured = how), getConfiguration: () => (mode ? { ...did.configured, toneMapping: { mode } } : { format: did.configured.format }), getCurrentTexture: () => ({ createView: () => ({}) }),
    };
    return it;
  };
  const gpu = { requestAdapter: async () => (adapter ? { requestDevice: async () => device } : null) };
  const hears = new Set();
  const media = (query) => ({ get matches() { return query.includes("dynamic-range") && did.bright; }, addEventListener: (_, f) => hears.add(f), removeEventListener: (_, f) => hears.delete(f) });
  /** The window goes to another screen. */
  const move = (to) => { did.bright = to; for (const f of [...hears]) f(); };
  did.bright = bright;
  return { gpu, media, did, lose, move, hears, over: () => (document.createElement = make) };
}
const soon = () => new Promise((go) => setTimeout(go, 5));
const state = { theme: { light: false }, still: false, w: 400, h: 200 };
/** A picture in a page with its layer. */
async function layered(how) {
  const it = made(how), root = { dataset: {} };
  parse('<body><div id="box"></div></body>');
  const element = Object.assign(document.createElement("canvas"), { width: 800, height: 400 });
  $("box").append(element);
  let told = 0;
  const glow = glowing(element, () => told++, { gpu: it.gpu, media: it.media, root });
  assert.equal(glow.begin(state), null, "not before it is ready");
  await soon();
  return { ...it, root, element, glow, told: () => told, layer: () => $("box").children[1] ?? null };
}

test("where a browser and a screen can show it, a layer lies over the picture and gets the finished picture and what glows", async () => {
  const it = await layered();
  assert.equal(it.told(), 1, "the picture is drawn once more as soon as it is ready");
  assert.deepEqual([it.did.configured.format, it.did.configured.toneMapping, it.did.configured.alphaMode], ["rgba16float", { mode: "extended" }, "premultiplied"]);
  assert.equal(globalThis.labHdr, true, "the menu has a switch for it");
  assert.equal(it.layer().style.pointerEvents, "none", "a hand reaches the picture under it");
  const on = it.glow.begin(state);
  assert.ok(on);
  it.glow.show();
  assert.equal(it.did.drawn, 1);
  assert.deepEqual(it.did.copied.map(([source, size]) => [source === it.element, size]), [[true, [800, 400]], [false, [800, 400]]]);
  assert.equal(it.layer().style.visibility, "");
  it.glow.begin(state);
  it.glow.show();
  assert.equal(it.did.textures, 2, "none new as long as the size is the same");
  it.glow.destroy();
  assert.deepEqual([it.layer(), it.did.destroyed, it.glow.begin(state), globalThis.labHdr, it.hears.size, it.told()], [null, 1, null, false, 0, 1]);
  it.over();
});

test("it goes on a light page, for a still, when it is switched off, and on a screen that is not as bright", async () => {
  const it = await layered();
  const shows = (more) => {
    it.glow.begin(state);
    it.glow.show();
    const on = it.glow.begin({ ...state, ...more });
    const drawn = it.did.drawn;
    it.glow.show();
    assert.equal(it.did.drawn, on ? drawn + 1 : drawn);
    return [Boolean(on), it.layer().style.visibility !== "hidden"];
  };
  assert.deepEqual(shows({}), [true, true]);
  assert.deepEqual(shows({ theme: { light: true } }), [false, false]);
  assert.deepEqual(shows({ still: true }), [false, false]);
  it.root.dataset.hdr = "off";
  assert.equal(it.glow.begin(state), null);
  it.root.dataset.hdr = "on";
  it.move(false);
  assert.deepEqual([it.told(), globalThis.labHdr, it.glow.begin(state)], [2, false, null], "a picture that stands still is drawn again too, and the menu has no switch");
  it.move(true);
  assert.deepEqual([it.told(), globalThis.labHdr, Boolean(it.glow.begin(state))], [3, true, true]);
  it.lose();
  await soon();
  assert.deepEqual([it.layer(), it.glow.begin(state), globalThis.labHdr, it.told()], [null, null, false, 4], "a device that is lost leaves the usual picture");
  it.over();
});

test("a browser that has no WebGPU, no brighter tones or no such screen shows the usual picture and no switch", async () => {
  for (const [how, why] of [[{ mode: null }, "tones"], [{ mode: "standard" }, "tones"], [{ adapter: false }, "card"], [{ bright: false }, "screen"]]) {
    globalThis.labHdr = false;
    const it = await layered(how);
    assert.deepEqual([it.layer(), it.told(), it.glow.begin(state), globalThis.labHdr], [null, 0, null, false], JSON.stringify(how));
    assert.equal(globalThis.labHdrWhy, WHY[why], "the menu can say why");
    it.glow.show();
    it.glow.destroy();
    assert.equal(globalThis.labHdrWhy, "", "and says nothing once the lab is gone");
    it.over();
  }
  glowing(document.createElement("canvas"), () => {}, { gpu: undefined });
  assert.equal(globalThis.labHdrWhy, WHY.gpu);
  globalThis.labHdrWhy = "";
});

test("a window that goes from a usual screen to a bright one gets the layer then, and only one", async () => {
  const it = await layered({ bright: false });
  let asked = 0;
  const { requestAdapter } = it.gpu;
  it.gpu.requestAdapter = () => (asked++, requestAdapter());
  assert.deepEqual([it.layer(), globalThis.labHdr], [null, false]);
  for (const to of [true, false, true]) it.move(to);
  await soon();
  assert.deepEqual([asked, it.told(), globalThis.labHdr, Boolean(it.layer()), Boolean(it.glow.begin(state))], [1, 1, true, true, true]);
  it.glow.destroy();
  it.over();
});

test("the strip on the benchmark page goes from black past white along the curve of sRGB, and says what the browser says", async () => {
  assert.deepEqual([coded(0), +coded(1).toFixed(9)], [0, 1]);
  assert.ok(Math.abs(coded(0.25) - 0.5371) < 1e-4 && Math.abs(coded(4) - 1.8248) < 1e-3, "a quarter of white, and four times it");
  assert.ok(STEPS.every((it, i) => !i || it > STEPS[i - 1]) && STEPS.includes(1));
  for (const [how, says, shows] of [[{}, /this screen can too/, true], [{ bright: false }, new RegExp(WHY.screen), true], [{ mode: null }, new RegExp(WHY.tones), false], [{ adapter: false }, new RegExp(WHY.card), false]]) {
    const it = made(how);
    parse('<body><div id="strip" hidden></div><p id="says"></p></body>');
    await ramp($("strip"), $("says"), { gpu: it.gpu, media: it.media });
    assert.match($("says").textContent, says);
    assert.equal(!$("strip").hidden, shows);
    assert.equal(it.did.drawn, shows ? 1 : 0);
    if (shows) {
      assert.equal($("strip").children[1].children.map(({ textContent }) => textContent).join(" "), "black 1/4 white 1.5× 2× 3× 4× 8×");
      it.move(!it.did.bright);
      assert.equal(it.did.drawn, 2, "and again on another screen");
      it.lose();
      await soon();
      assert.deepEqual([$("strip").hidden, $("strip").children.length, it.hears.size], [true, 0, 0], "a strip that the card no longer draws goes");
      assert.match($("says").textContent, new RegExp(WHY.card));
    }
    it.over();
  }
  for (const part of ["createShaderModule", "createRenderPipeline", "createCommandEncoder"]) {
    const it = made(), device = await (await it.gpu.requestAdapter()).requestDevice(), usual = device[part];
    device[part] = () => { throw new Error(part); };
    parse('<body><div id="strip" hidden></div><p id="says"></p></body>');
    await ramp($("strip"), $("says"), { gpu: it.gpu, media: it.media });
    assert.deepEqual([$("strip").hidden, it.did.destroyed, it.hears.size], [true, 1, 0], part);
    assert.match($("says").textContent, new RegExp(WHY.card), part);
    device[part] = usual;
    it.over();
  }
});

test("in the laser lab the light glows once there is some, in the same places as in the picture, and nothing else does", async () => {
  const demo = find("laser");
  /** Writes down every shape that is filled, with its colour. */
  const recorder = () => {
    const did = [];
    let path = [];
    const c = new Proxy({ did, fillStyle: "", globalAlpha: 1, canvas: { width: 900, height: 600 } }, {
      get: (it, k) => (k in it ? it[k] : k === "measureText" ? () => ({ width: 10 }) : k === "beginPath" ? () => { path = []; } : k === "moveTo" || k === "lineTo" ? (...p) => { path.push(p.map((v) => Math.round(v))); }
        : k === "fill" ? () => { did.push([it.fillStyle, JSON.stringify(path)]); } : () => ({ addColorStop() {} })),
      set: (it, k, v) => { it[k] = v; return true; },
    });
    return c;
  };
  parse('<body><div id="s"></div></body>');
  const drawn = (params, seconds) => {
    const its = { ...defaults(demo), ...params }, going = demo.simulate(its, { random: () => 0.5 });
    for (let t = 0; t < seconds; t += 0.05) going.advance(0.05);
    const [c, glow] = [recorder(), recorder()];
    demo.pictures.stage.still(c, { params: its, frame: going.frame(), t: seconds, w: 900, h: 600, theme: themes.dark, keep: {}, still: false, hands: false, room: 0, head: 0, glow });
    return [c.did, glow.did];
  };
  const [picture, light] = drawn({}, 6);
  assert.ok(light.length > 3, `${light.length} strips of light`);
  for (const [colour, shape] of light) assert.ok(picture.some(([same, its]) => same === colour && its === shape), shape);
  assert.ok(light.length < picture.length / 2);
  const { apart } = themes.dark;
  for (const [colour] of light) assert.ok(apart.includes(colour), colour);
});
