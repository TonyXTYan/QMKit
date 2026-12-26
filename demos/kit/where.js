// Where the libraries come from that a demo may work with instead of js/qmkit.js, when the demos are loaded as modules. Each is fetched
// when it is first needed. In a bundle, which is one file by itself, tools/bundle.mjs puts another in its place.

/** The bytes of a file by its path from here. With the mark that tools/fresh.mjs gave this module, so that no older one comes out of the browser's store. */
export async function bytes(path) {
  const answer = await fetch(new URL(path + new URL(import.meta.url).search, import.meta.url));
  if (!answer.ok) throw new Error("it is not on this copy of the site");
  return answer.arrayBuffer();
}
/** The module that opens the library in Rust, whose WebAssembly is among those files. */
export const rust = () => import("../../rust/qmkit-wasm/js/qmkit_wasm.js");
/** The one that opens the passes of the quantum fluid in Rust. */
export const rows = () => import("../../js/fluid-rust.js");
/** The one that steps a wave on the graphics card. */
export const webgpu = () => import("../../js/qmkit-webgpu.js");
