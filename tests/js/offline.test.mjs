// The labs without a network: the site as tools/build_gallery.sh writes it, with its worker, sw.js. That comes from the shared pages, tools/pages/worker.js,
// and has its own tests there. Here is what only the whole site can show: that a lab's page leads to all that it needs.
//
//     node --test tests/js/offline.test.mjs

import { after, before, test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { demos } from "../../demos/index.js";
import { kept } from "../../tools/pages/kept.mjs";

let site;
before(() => {
  site = mkdtempSync(join(tmpdir(), "qmkit-offline-"));
  execFileSync("bash", [fileURLToPath(new URL("../../tools/build_gallery.sh", import.meta.url)), join(site, "demo"), join(site, "demos"), site], { stdio: "ignore" });
});
after(() => rmSync(site, { recursive: true, force: true }));

test("a lab that was opened has all that it needs without a network, and is not large", async () => {
  const its = kept(site);
  await its.keep(["demo/double-slit/?screen=1"]);
  assert.deepEqual(await its.lost(), []);
  for (const file of ["demo/double-slit/", "demo/double-slit.js", "demo/main.js", "demo/kit/worker.js", "demo/style.css"]) assert.ok(its.names().has(file), file);
  assert.ok(!its.names().has("demo/hofstadter.js"), "and none of the others");
  assert.ok((await its.weight()) < 3, `${await its.weight()} MB`);
});

test("all labs can be kept, each with its own script, in about the size of a few photographs", async () => {
  const its = kept(site);
  const pages = [...demos.map(({ name }) => `demo/${name}/`), ""];
  assert.deepEqual(await its.keep(pages), { kept: pages.length, of: pages.length, failed: 0 });
  assert.deepEqual(await its.lost(), []);
  for (const { name } of demos) assert.ok(its.names().has(`demo/${name}.js`), name);
  assert.ok(![...its.names()].some((it) => it.endsWith(".mp4")));
  assert.ok((await its.weight()) < 25, `${await its.weight()} MB`);
});
