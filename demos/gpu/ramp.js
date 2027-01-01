// A strip from black to several times white, to see with one's own eyes how far a browser and a screen go: a browser may take the setting for it and show nothing of it, and only an eye can tell.
// What a lab does with such light is in ../kit/glow.js.

import { WHY, brighter } from "../kit/glow.js";

/** How much light each patch sends out, with white at 1. */
export const STEPS = [0, 0.25, 1, 1.5, 2, 3, 4, 8];
/** The number that sRGB has for so much light. Past white its curve simply goes on. */
export const coded = (light) => (light <= 0.0031308 ? 12.92 * light : 1.055 * light ** (1 / 2.4) - 0.055);
const named = (light) => (light === 0 ? "black" : light === 1 ? "white" : light < 1 ? `1/${1 / light}` : `${light}×`);
const SHADER = `
@vertex fn corner(@builtin(vertex_index) i: u32) -> @builtin(position) vec4f {
  return vec4f(vec2f(f32((i << 1u) & 2u), f32(i & 2u)) * 2.0 - 1.0, 0.0, 1.0);
}
@fragment fn patches(@builtin(position) at: vec4f) -> @location(0) vec4f {
  let all = array<f32, ${STEPS.length}>(${STEPS.map((it) => coded(it).toFixed(4)).join(", ")});
  return vec4f(vec3f(all[min(u32(at.x / WIDE), ${STEPS.length - 1}u)]), 1.0);
}`;
const PATCH = 100; // pixels

/** Draws the strip into `box` with its names under it, and says in `said` what the browser says of itself. */
export async function ramp(box, said, { gpu = globalThis.navigator?.gpu, media = globalThis.matchMedia } = {}) {
  const made = await brighter(gpu).catch(() => ({ why: "card" }));
  if (made.why) return void (said.textContent = `There is none here: ${WHY[made.why]}.`);
  const { device, canvas, context, format } = made;
  Object.assign(canvas, { width: PATCH * STEPS.length, height: PATCH });
  canvas.setAttribute("role", "img");
  canvas.setAttribute("aria-label", `Patches side by side: ${STEPS.map(named).join(", ")}`);
  const module = device.createShaderModule({ code: SHADER.replace("WIDE", PATCH.toFixed(1)) });
  const pipeline = device.createRenderPipeline({ layout: "auto", vertex: { module, entryPoint: "corner" }, fragment: { module, entryPoint: "patches", targets: [{ format }] }, primitive: { topology: "triangle-list" } });
  const names = document.createElement("div");
  for (const light of STEPS) names.append(Object.assign(document.createElement("span"), { textContent: named(light) }));
  box.replaceChildren(canvas, names);
  box.hidden = false;
  const draw = () => {
    const commands = device.createCommandEncoder();
    const pass = commands.beginRenderPass({ colorAttachments: [{ view: context.getCurrentTexture().createView(), loadOp: "clear", storeOp: "store", clearValue: [0, 0, 0, 1] }] });
    pass.setPipeline(pipeline);
    pass.draw(3);
    pass.end();
    device.queue.submit([commands.finish()]);
  };
  const wide = media?.("(dynamic-range: high)");
  const tell = () => {
    draw();
    said.textContent = wide?.matches ? "This browser says that it can, and that this screen can too." : `This browser says that it can, but that ${WHY.screen}.`;
  };
  tell();
  wide?.addEventListener?.("change", tell); // the window has gone to another screen
}
