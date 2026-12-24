// Runs the JavaScript examples in the documentation and compares every value that a comment states, as examples.py does for Python.
//
//     node tests/docs/examples.mjs [WASM]      WASM: the built module, which then stands in for js/qmkit.js
//
// The blocks of a page run in order as one module. In a line such as    well.energy(1);   // 4.9348  in units of ...
// the comment starts with the value. The demos run in tests/js/page.mjs, which stands in for a browser.

import { mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { encoders } from "../js/encoder.mjs";
import { parse, settle } from "../js/page.mjs";

const root = fileURLToPath(new URL("../..", import.meta.url));
const at = (file) => pathToFileURL(join(root, file)).href;
const wasm = process.argv[2];
const temporary = mkdtempSync(join(tmpdir(), "qmkit-docs-"));
let values = 0;
let ran = 0;
const wrong = [];

const flat = (v) => {
  if (v && typeof v === "object") return (ArrayBuffer.isView(v) || Array.isArray(v) ? [...v] : Object.values(v)).flatMap(flat);
  return [v];
};
/** Whether the value rounds to what is stated, to as many digits as are given. */
export function agree(value, stated) {
  const got = flat(value);
  if (got.some((v) => typeof v === "string" || typeof v === "boolean")) return JSON.stringify(value) === JSON.stringify(JSON.parse(stated));
  const want = stated.match(/[-+]?\d+(?:\.\d+)?(?:e[-+]?\d+)?/g) ?? [];
  return want.length === got.length && want.every((text, i) => {
    const [mantissa, power = 0] = text.split("e");
    const unit = 10 ** (Number(power) - (mantissa.split(".")[1] ?? "").length);
    return Number.isFinite(got[i]) && Math.abs(got[i] - Number(text)) <= 0.51 * unit * (1 + 1e-9);
  });
}
globalThis.stated = (value, text, where) => {
  values++;
  if (!agree(value, text)) wrong.push(`${where} gives ${JSON.stringify(value)}, not ${text}`);
};

encoders(() => true);
globalThis.fetch = async () => ({ arrayBuffer: async () => readFileSync(wasm).buffer });
const kit = await import(at("demos/index.js"));
await import(at("dist/qmkit-demos.js"));
globalThis.QMKitDemos ??= globalThis.window?.QMKitDemos;

const pages = ["README.md", ...["docs", "spec"].flatMap((dir) => readdirSync(join(root, dir)).filter((f) => f.endsWith(".md")).map((f) => `${dir}/${f}`))];
for (const page of pages) {
  if (page === "docs/design.md") continue; // a sketch, with values left out
  const text = readFileSync(join(root, page), "utf8");
  let code = "";
  for (const m of text.matchAll(/^```js(?: live)?\n([\s\S]*?)^```$/gm)) {
    if (m[1].includes("qmkit_wasm.js") && !wasm) {
      console.log(`left out ${page}, the WebAssembly example, which needs the built module`);
      continue;
    }
    if (m[1].includes("qmkit-webgpu.js") && wasm) {
      console.log(`left out ${page}, the WebGPU example, which goes with js/qmkit.js`);
      continue;
    }
    const first = text.slice(0, m.index).split("\n").length + 1;
    ran++;
    m[1].split("\n").forEach((line, i) => {
      if (/^import \* as qm from/.test(line) && code.includes("qmkit.js")) return; // once is enough for a module
      const [, space, it, value] = /^(\s*)(?!const |let |return |import |\/\/)(\S.*?);\s*\/\/ ("[^"]*"|\S.*?)(?:  .*|, [a-z].*| or so)?$/.exec(line) ?? [];
      code += value && /^(?:[-\d["{(]|true|false)/.test(value) ? `${space}stated((${it}), ${JSON.stringify(value)}, "${page}:${first + i}");\n` : `${line}\n`;
    });
  }
  if (!code) continue;
  parse(`<body><div></div></body>`);
  const element = document.querySelector("div");
  Object.assign(globalThis, { element, mount: kit.mount, still: kit.still, run: kit.run });
  code = code
    .replace(/"\.\/qmkit\.js"/g, JSON.stringify(wasm ? pathToFileURL(join(temporary, "wasm.mjs")).href : at("js/qmkit.js")))
    .replace(/"\.\/qmkit-webgpu\.js"/g, JSON.stringify(at("js/qmkit-webgpu.js")))
    .replace(/"\.\/qmkit_wasm\.js"/g, JSON.stringify(at("rust/qmkit-wasm/js/qmkit_wasm.js")))
    .replace(/"\.\/demos\/index\.js"/g, JSON.stringify(at("demos/index.js")))
    .replace(/"\.\/(js\/[a-z-]+\.js)"/g, (_, module) => JSON.stringify(at(module))); // the modules beside the library
  if (wasm) writeFileSync(join(temporary, "wasm.mjs"), `import { readFileSync } from "node:fs";
import { load } from ${JSON.stringify(at("rust/qmkit-wasm/js/qmkit_wasm.js"))};
export const { Grid, Grid2D, wells, scatter, packets, fourier, superpose, solve1d, solve2d, evolve1d, evolve2d, phaseSpace, hydrogen, units, qubit, spin, matrix, levels, density, feedback, fluid, lindblad, fock, cavity, hubbard, uncertainty, conventions } = load(readFileSync(${JSON.stringify(wasm)}));\n`);
  const file = join(temporary, `${page.replaceAll("/", "-")}.mjs`);
  writeFileSync(file, code);
  try {
    await import(pathToFileURL(file).href);
    if (/mount\(/.test(code)) {
      settle([element]);
      if (!element.querySelectorAll("canvas").length) wrong.push(`${page}: the mounted demo has no picture`);
    }
  } catch (e) {
    wrong.push(`${page}: ${e.stack.split("\n").slice(0, 3).join(" ")}`);
  }
}
rmSync(temporary, { recursive: true });
console.log(`${wasm ? "wasm" : "qmkit.js"}: ${values} values in ${ran} examples, ${wrong.length} wrong`);
for (const w of wrong) console.log(`  ${w}`);
process.exit(wrong.length || !values ? 1 : 0);
