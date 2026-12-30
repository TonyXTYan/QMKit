// Turns modules into one plain script, for a page that cannot load modules: one opened from a folder, a TeXCast deck, another build.
// No dependencies: it knows only the forms of import and export that this repository uses, and stops at any other.
//
//     node tools/bundle.mjs            writes dist/qmkit-demos.js and dist/qmkit.js
//     node tools/bundle.mjs --check    fails if they are not what it would write
//     node tools/bundle.mjs --one examples/texcast/revolutions/film.js to.js    makes one from another module, as for a deck's own component
//     node tools/bundle.mjs --one ... to.js --rows rows-simd.wasm    puts the passes of js/fluid.js in Rust into it, which tools/build_wasm.sh makes. It works without them, only slower

import { readFileSync, writeFileSync, mkdirSync } from "node:fs";
import { dirname, relative, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const root = fileURLToPath(new URL("..", import.meta.url));

// The licence asks to travel with every copy, and these scripts are copied one at a time.
const LICENCE = readFileSync(resolve(root, "LICENSE"), "utf8").trimEnd().split("\n").map((line) => `// ${line}`.trimEnd()).join("\n");

// A worker cannot be started from a file here, so it is started from this script's own text.
const THREAD = `
import { knows } from "./known.js";
export function worker(demo) {
  if (typeof Worker === "undefined" || typeof Blob === "undefined" || !knows(demo)) return null;
  const url = URL.createObjectURL(new Blob(["(" + BUNDLE + ")()"], { type: "text/javascript" }));
  try {
    return new Worker(url);
  } catch {
    return null;
  } finally {
    setTimeout(() => URL.revokeObjectURL(url), 10000);
  }
}`;

// Nor are there files beside this one, so nothing in it can be fetched later: every demo is in it, and all that they may need.
const WHERE = `
import * as glue from "../../rust/qmkit-wasm/js/qmkit_wasm.js";
import * as card from "../../js/qmkit-webgpu.js";
export const bytes = async () => { throw new Error("this one script has only JavaScript in it, not the Rust version"); };
export const rows = async () => { throw new Error("nor has it the passes of the quantum fluid in Rust"); };
export const rust = async () => glue;
export const webgpu = async () => card;`;
const LATER = `
import * as it from "./film.js";
export const film = async () => it;`;
const INSIDE = `
import * as it from "./handoff-view.js";
export const inside = async () => it;`;
const OPEN = `
import { find } from "./all.js";
export const open = async (name) => find(name);`;

function bundle(entry, name, note, { swap = {}, also = [] } = {}) {
  const order = [];
  const seen = new Map();
  const visit = (file) => {
    if (seen.has(file)) {
      if (!seen.get(file)) throw new Error(`${relative(root, file)} imports itself, by way of others`);
      return;
    }
    seen.set(file, false);
    const id = `m_${relative(root, file).replace(/\W/g, "_")}`;
    const source = (swap[relative(root, file)] ?? readFileSync(file, "utf8")).replace(LICENCE, ""); // once, at the top, is enough
    const from = (path) => {
      const other = resolve(dirname(file), path);
      visit(other);
      return `m_${relative(root, other).replace(/\W/g, "_")}`;
    };
    const names = (list) => list.split(",").map((s) => s.trim()).filter(Boolean).map((s) => s.split(/\s+as\s+/));
    const out = []; // what it exports, as members of an object
    const spread = [];
    const body = source
      .replace(/^import \* as (\w+) from "(.+?)";$/gm, (_, as, path) => `const ${as} = ${from(path)};`)
      .replace(/^import \{([^}]*)\} from "(.+?)";$/gm, (_, list, path) => `const { ${names(list).map(([a, b]) => (b ? `${a}: ${b}` : a)).join(", ")} } = ${from(path)};`)
      .replace(/^import (\w+) from "(.+?)";$/gm, (_, as, path) => `const ${as} = ${from(path)}.default;`)
      .replace(/^export \* from "(.+?)";$/gm, (_, path) => (spread.push(`...${from(path)}`), ""))
      .replace(/^export \{([^}]*)\} from "(.+?)";$/gm, (_, list, path) => {
        const it = from(path);
        for (const [a, b = a] of names(list)) out.push(`${b}: ${it}.${a}`);
        return "";
      })
      .replace(/^export \{([^}]*)\};$/gm, (_, list) => {
        for (const [a, b = a] of names(list)) out.push(a === b ? a : `${b}: ${a}`);
        return "";
      })
      .replace(/^export default /gm, () => (out.push("default: it_"), "const it_ = "))
      .replace(/^export (const|let|class|function\*?|async function) (\w+)/gm, (_, kind, what) => (out.push(what), `${kind} ${what}`))
      .replace(/^export const \{/gm, () => {
        throw new Error(`${relative(root, file)}: export each name by itself`);
      });
    const left = /^(import|export)\b.*$|\bimport\.meta\b.*$/m.exec(body.replace(/^\s*\/\/.*$/gm, ""));
    if (left) throw new Error(`${relative(root, file)}: tools/bundle.mjs does not know "${left[0]}"`);
    order.push(`// ${relative(root, file)}\nconst ${id} = (() => {\n${body.trim()}\nreturn { ${[...spread, ...out].join(", ")} };\n})();`);
    seen.set(file, true);
    return id;
  };
  visit(resolve(root, entry));
  for (const more of also) visit(resolve(root, more));
  const last = [entry, ...also].map((f) => `...m_${f.replace(/\W/g, "_")}`).join(", ");
  const code = `"use strict";\n${order.join("\n\n")}\n\nreturn { ${last} };`;
  return `// ${note}\n// Made by tools/bundle.mjs from ${entry}. Change that, not this.\n//\n${LICENCE}\n(function () {\nconst BUNDLE = function QMKitBundle() {\nconst BUNDLE = QMKitBundle;\n${code}\n};\nglobalThis.${name} = BUNDLE();\n})();\n`;
}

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
