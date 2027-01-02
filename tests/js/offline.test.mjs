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
import { held, kept } from "../../tools/pages/kept.mjs";
import { lasting } from "../../tools/pages/lasting.mjs";

let site;
before(() => {
  site = mkdtempSync(join(tmpdir(), "qmkit-offline-"));
  execFileSync("bash", [fileURLToPath(new URL("../../tools/build_gallery.sh", import.meta.url)), join(site, "lab"), join(site, "demos"), site], { stdio: "ignore" });
  lasting(site); // as tools/build_site.sh does at its end
});
after(() => rmSync(site, { recursive: true, force: true }));

test("a lab that was opened has all that it needs without a network, and is not large", async () => {
  const its = kept(site);
  await its.keep(["lab/double-slit/?screen=1"]);
  assert.deepEqual(await its.lost(), []);
  for (const file of ["lab/double-slit/", "lab/double-slit.js", "lab/main.js", "lab/kit/worker.js", "lab/style.css"]) assert.ok(its.names().has(file), file);
  assert.ok(!its.names().has("lab/hofstadter.js"), "and none of the others");
  assert.ok((await its.weight()) < 3, `${await its.weight()} MB`);
});

test("all labs can be kept, each with its own script, in about the size of a few photographs", async () => {
  const its = kept(site);
  const pages = [...demos.map(({ name }) => `lab/${name}/`), ""];
  assert.deepEqual(await its.keep(pages), { kept: pages.length, of: pages.length, failed: 0 });
  assert.deepEqual(await its.lost(), []);
  for (const { name } of demos) assert.ok(its.names().has(`lab/${name}.js`), name);
  assert.ok(![...its.names()].some((it) => it.endsWith(".mp4")));
  assert.ok((await its.weight()) < 25, `${await its.weight()} MB`);
});

test("a visitor fetches each picture, clip and font once: the worker gives it again without the network, a clip in ranges too", async () => {
  const { all, wrong } = await held(site);
  assert.ok(all.filter((it) => it.includes(".mp4?c=")).length >= demos.length, `${all.length} files`);
  assert.deepEqual(wrong, []);
});
