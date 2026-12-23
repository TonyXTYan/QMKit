// Adds the site of another branch to a site that tools/build_site.sh has built, as a preview beside it:
//
//     node tools/add_preview.mjs SITE CHECKOUT BRANCH       claude/dev goes to SITE/claude-dev/
//
// CHECKOUT is a working copy of that branch, and is built by its own tools/build_site.sh. Nothing else in SITE changes except
// previews.json, which gains a line, so the site itself is the same with a preview as without. Search engines are asked to pass over it.

import { execFileSync } from "node:child_process";
import { readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";

const [site, checkout, branch] = process.argv.slice(2);
if (!branch) throw new Error("usage: node tools/add_preview.mjs SITE CHECKOUT BRANCH");
const name = branch.replace(/[^\w.-]/g, "-"); // where tonyxtyan.github.io/previews/ looks for it
const out = resolve(site, name);

execFileSync("bash", [resolve(checkout, "tools/build_site.sh"), out], { stdio: "inherit" });
rmSync(join(out, "previews.json"), { force: true });
for (const file of readdirSync(out, { recursive: true }).filter((f) => f.endsWith(".html"))) {
  const page = readFileSync(join(out, file), "utf8");
  writeFileSync(join(out, file), page.replace("<head>", '<head>\n<meta name="robots" content="noindex">'));
}
const sha = execFileSync("git", ["-C", checkout, "rev-parse", "--short=7", "HEAD"], { encoding: "utf8" }).trim();
const list = join(site, "previews.json");
const manifest = JSON.parse(readFileSync(list, "utf8"));
manifest.previews.push({ path: `${name}/`, label: `Preview of ${branch}`, branch, sha });
writeFileSync(list, `${JSON.stringify(manifest, null, 2)}\n`);
console.log(`preview of ${branch} at ${sha} written to ${out}`);
