// Turns modules into one plain script, for a page that cannot load modules: one opened from a folder, a TeXCast deck, another build. How is in script.mjs.
//
//     node tools/bundle.mjs            writes dist/qmkit-demos.js and dist/qmkit.js
//     node tools/bundle.mjs --check    fails if they are not what it would write
//     node tools/bundle.mjs --slide bloch to/    writes the slide that a lab comes with, to/bloch.tex, and the script with that lab alone, to/qmkit-bloch.js. --slide all does every one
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

/** One lab as a script by itself, which a deck of one lab loads in a sixth of the time. */
const alone = (name) => script("demos/alone.js", "QMKitSlide", `QMKit's lab "${name}" as one plain script, for a TeXCast deck: the component qmkit-${name}.`, {
  root, by: "tools/bundle.mjs", licence, also: ["demos/kit/worker.js"],
  swap: {
    "demos/alone.js": `import lab from "./${name}.js";\nimport { know } from "./kit/known.js";\nimport { component } from "./kit/slide.js";\nknow(lab);\nif (typeof globalThis.TeXCast?.component === "function") TeXCast.component("qmkit-${name}", component(lab));\n`,
    "demos/open.js": `import lab from "./${name}.js";\nexport const open = async () => lab;`,
    "demos/kit/thread.js": THREAD, "demos/kit/later.js": LATER, "demos/parts/handoff-later.js": INSIDE,
    "demos/kit/where.js": WHERE.replace(/^import.*$/gm, "").replace(/=> (glue|card)/g, "=> null"),
  },
});
const slide = process.argv.indexOf("--slide");
if (slide > 0) {
  const [{ demos }, { placed }, { deckOf, slideOf }] = await Promise.all(["all", "kit/slide", "kit/deck"].map((file) => import(`../demos/${file}.js`)));
  const [name, to] = process.argv.slice(slide + 1);
  const some = demos.filter((lab) => lab.slide && (name === "all" || lab.name === name));
  if (!some.length || !to) throw new Error(`say which lab and where to: --slide bloch to/. Those with a slide are ${demos.filter((lab) => lab.slide).map((lab) => lab.name).join(", ")}`);
  mkdirSync(resolve(to), { recursive: true });
  for (const lab of some) {
    const file = `qmkit-${lab.name}.js`;
    const text = alone(lab.name);
    writeFileSync(resolve(to, file), text);
    writeFileSync(resolve(to, `${lab.name}.tex`), deckOf(slideOf(lab, { kit: "qmkit", script: file, placed: placed(lab) }), { kit: "QMKit", title: lab.title }));
    console.log(`${lab.name}.tex, ${file}: ${(text.length / 1024).toFixed(0)} KB`);
  }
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
