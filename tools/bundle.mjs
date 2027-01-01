// Turns modules into one plain script, for a page that cannot load modules: one opened from a folder, a TeXCast deck, another build. How is in script.mjs.
//
//     node tools/bundle.mjs            writes dist/qmkit-demos.js and dist/qmkit.js
//     node tools/bundle.mjs --check    fails if they are not what it would write
//     node tools/bundle.mjs --one examples/texcast/revolutions/film.js to.js    makes one from another module, as for a deck's own component
//     node tools/bundle.mjs --one ... to.js --rows rows-simd.wasm    puts the passes of js/fluid.js in Rust into it, which tools/build_wasm.sh makes. It works without them, only slower

import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { dirname, relative, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { LATER, OPEN, THREAD, script } from "./script.mjs";

const root = fileURLToPath(new URL("..", import.meta.url));

const licence = readFileSync(resolve(root, "LICENSE"), "utf8");
const bundle = (entry, name, note, more) => script(entry, name, note, { root, by: "tools/bundle.mjs", licence, ...more });

// Nor are there files beside this one, so nothing in it can be fetched later: every demo is in it, and all that they may need.
const WHERE = `
import * as glue from "../../rust/qmkit-wasm/js/qmkit_wasm.js";
import * as card from "../../js/qmkit-webgpu.js";
export const bytes = async () => { throw new Error("this one script has only JavaScript in it, not the Rust version"); };
export const rows = async () => { throw new Error("nor has it the passes of the quantum fluid in Rust"); };
export const rust = async () => glue;
export const webgpu = async () => card;`;
const INSIDE = `
import * as it from "./handoff-view.js";
export const inside = async () => it;`;

const one = process.argv.indexOf("--one");
if (one > 0) {
  const [entry, to] = process.argv.slice(one + 1);
  if (!entry || !to) throw new Error("say which module and where to: --one examples/texcast/revolutions/film.js to.js");
  const rows = process.argv.indexOf("--rows");
  const bytes = rows > 0 ? `Uint8Array.from(atob("${readFileSync(resolve(process.argv[rows + 1])).toString("base64")}"), (c) => c.charCodeAt(0))` : "null";
  const text = bundle(relative(root, resolve(entry)), "QMKitPart", "A part of QMKit as one plain script.", { swap: {
    "demos/kit/own.js": `export const own = BUNDLE;\nexport const rowsInside = () => ${bytes};`,
    "demos/kit/where.js": WHERE.replace(/^import.*$/gm, "").replace(/=> (glue|card)/g, "=> null"),
  } });
  mkdirSync(dirname(resolve(to)), { recursive: true });
  writeFileSync(resolve(to), text);
  console.log(`${to}: ${(text.length / 1024).toFixed(0)} KB`);
  process.exit(0);
}

const made = {
  "dist/qmkit-demos.js": bundle("demos/bundle.js", "QMKitDemos", "QMKit's labs as one plain script: window.QMKitDemos, and TeXCast components on a TeXCast deck.", {
    swap: { "demos/kit/thread.js": THREAD, "demos/kit/where.js": WHERE, "demos/kit/later.js": LATER, "demos/parts/handoff-later.js": INSIDE, "demos/open.js": OPEN }, also: ["demos/kit/worker.js"],
  }),
  "dist/qmkit.js": bundle("js/qmkit.js", "QMKit", "QMKit as one plain script: window.QMKit."),
};
let stale = false;
mkdirSync(resolve(root, "dist"), { recursive: true });
for (const [file, text] of Object.entries(made)) {
  if (process.argv.includes("--check")) {
    let now = "";
    try {
      now = readFileSync(resolve(root, file), "utf8");
    } catch { /* not there, so stale */ }
    if (now !== text) {
      stale = true;
      console.error(`${file} is not what the sources give: run node tools/bundle.mjs`);
    }
  } else {
    writeFileSync(resolve(root, file), text);
    console.log(`${file}: ${(text.length / 1024).toFixed(0)} KB`);
  }
}
process.exit(stale ? 1 : 0);
