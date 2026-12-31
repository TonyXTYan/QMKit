// The labs without a network: the site as tools/build_gallery.sh writes it, with its own worker, sw.js, on just enough of a browser. The worker comes from the
// shared pages, tools/pages/worker.js, and has its own tests there. Here is what only the whole site can show: that a lab's page leads to all that it needs.
//
//     node --test tests/js/offline.test.mjs

import { after, before, test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, statSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import vm from "node:vm";
import { demos } from "../../demos/index.js";

const AT = "https://kits.example/QMKit/";
const TYPES = { js: "text/javascript", css: "text/css", html: "text/html; charset=utf-8", webp: "image/webp" };
let site;
before(() => {
  site = mkdtempSync(join(tmpdir(), "qmkit-offline-"));
  execFileSync("bash", [fileURLToPath(new URL("../../tools/build_gallery.sh", import.meta.url)), join(site, "demo"), join(site, "demos"), site], { stdio: "ignore" });
});
after(() => rmSync(site, { recursive: true, force: true }));

/** The site's worker, with the files of the site as the network, and what it keeps. */
function browser() {
  const its = new Map(), heard = {};
  const store = {
    match: async (it) => its.get(it.url ?? it)?.clone(), put: async (it, answer) => void its.set(it.url ?? it, answer),
    keys: async () => [...its.keys()].map((url) => ({ url })), delete: async ({ url }) => its.delete(url),
  };
  const fetch = async (it) => {
    const url = it.url ?? it;
    if (!url.startsWith(AT)) return new Response("a font", { headers: { "content-type": "text/css" } });
    const file = join(site, url.slice(AT.length).replace(/[?#].*$/, "").replace(/(^|\/)$/, "$1index.html"));
    if (!existsSync(file) || !statSync(file).isFile()) return new Response("", { status: 404 });
    return new Response(readFileSync(file), { headers: { "content-type": TYPES[/\.(\w+)$/.exec(file)?.[1]] ?? "application/octet-stream" } });
  };
  const self = { registration: { scope: AT }, clients: {}, addEventListener: (type, f) => (heard[type] = f) };
  vm.runInNewContext(readFileSync(join(site, "sw.js"), "utf8"), { self, caches: { open: async () => store }, fetch, URL, Response, Promise, Set, Map, setTimeout, clearTimeout });
  const keep = async (pages) => {
    const all = [], waits = [];
    heard.message({ data: { keep: pages.map((page) => AT + page) }, ports: [{ postMessage: (it) => all.push(it) }], waitUntil: (it) => waits.push(it) });
    await Promise.all(waits);
    return all;
  };
  return { its, keep };
}
/** The addresses that the kept pages and scripts name and that are not kept, each with the file that names it. */
async function lost(its) {
  const gone = [];
  for (const [url, answer] of its) {
    if (!/javascript|html/.test(answer.headers.get("content-type"))) continue;
    for (const [, a, b, c] of (await answer.clone().text()).matchAll(/(?:from|import\(?|URL\()\s*["'](\.[^"']+)["']|<link rel="modulepreload" href="([^"]+)"|<script[^>]* src="([^"]+)"/g)) {
      const it = new URL(a ?? b ?? c, url).href;
      if (it.startsWith(AT) && !its.has(it)) gone.push(`${it.slice(AT.length)} in ${url.slice(AT.length)}`);
    }
  }
  return gone;
}
const weight = async (its) => (await Promise.all([...its.values()].map(async (it) => (await it.clone().arrayBuffer()).byteLength))).reduce((n, it) => n + it, 0) / 1e6;

test("a lab that was opened has all that it needs without a network, and is not large", async () => {
  const { its, keep } = browser();
  await keep(["demo/double-slit/?screen=1"]);
  assert.deepEqual(await lost(its), []);
  const names = [...its.keys()].map((url) => url.slice(AT.length).replace(/\?.*$/, ""));
  for (const file of ["demo/double-slit/", "demo/double-slit.js", "demo/main.js", "demo/kit/worker.js", "demo/style.css"]) assert.ok(names.includes(file), file);
  assert.ok(!names.includes("demo/hofstadter.js"), "and none of the others");
  assert.ok(await weight(its) < 3, `${await weight(its)} MB`);
});

test("all labs can be kept, each with its own script, in about the size of a few photographs", async () => {
  const { its, keep } = browser();
  const pages = [...demos.map(({ name }) => `demo/${name}/`), ""];
  const said = await keep(pages);
  assert.deepEqual({ ...said.at(-2) }, { kept: pages.length, of: pages.length, failed: 0 });
  assert.deepEqual(await lost(its), []);
  const names = new Set([...its.keys()].map((url) => url.slice(AT.length).replace(/\?.*$/, "")));
  for (const { name } of demos) assert.ok(names.has(`demo/${name}.js`), name);
  assert.ok(![...names].some((it) => it.endsWith(".mp4")));
  assert.ok(await weight(its) < 25, `${await weight(its)} MB`);
});
