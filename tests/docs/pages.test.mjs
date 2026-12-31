// The documentation as tools/docs/build.mjs writes it: every page is there, every link leads somewhere, and nothing is left unread.
//
//     node tests/docs/pages.test.mjs        after tools/build_docs.sh, which fetches what the build needs

import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { test } from "node:test";
import { anchor, check, mdOf, MOVED, pages, plain, read, root, tabs, trouble, write } from "../../tools/docs/build.mjs";
import { demos } from "../../demos/all.js";
import { LIST, list as settings } from "../../tools/docs/settings.mjs";
import { guided, guideOf } from "../../tools/guides.mjs";
import { PAGES } from "../../tools/pages.mjs";

const out = mkdtempSync(join(tmpdir(), "qmkit-docs-"));
process.on("exit", () => rmSync(out, { recursive: true, force: true }));
const all = write(out);
const html = new Map(pages.map(({ slug }) => [slug, readFileSync(join(out, slug, "index.html"), "utf8")]));

test("every file in docs/ and spec/ is a page, and so are the READMEs of Julia and the Wolfram Language", () => {
  const files = ["docs", "spec"].flatMap((dir) => readdirSync(join(root, dir)).filter((f) => f.endsWith(".md")).map((f) => `${dir}/${f}`));
  assert.deepEqual([...files, "julia/README.md", "wolfram/README.md"].sort(), pages.map((p) => p.file).sort());
});

test("links inside the site lead to a page and a heading that exist, or to a demo that does", () => {
  const known = new Set([...[...demos, ...PAGES].map((d) => `demo/${d.name}/`), ...demos.map((d) => `embed/${d.name}/`)]);
  for (const [slug, text] of html) {
    for (const [, href] of text.matchAll(/(?:href|src)="([^"]+)"/g)) {
      if (/^https:/.test(href)) continue;
      const { pathname, hash } = new URL(href, `https://site.example/docs/${slug && `${slug}/`}`);
      const to = pathname.slice(1);
      if (!to.startsWith("docs/")) {
        assert.ok(["", "llms.txt"].includes(to) || known.has(to), `${slug}: ${href}`);
        continue;
      }
      const file = to.slice("docs/".length);
      if (/\.\w+$/.test(file)) assert.ok(readFileSync(join(out, file)).length > 100, `${slug}: ${href}`);
      else {
        const page = html.get(file.replace(/\/$/, ""));
        assert.ok(page, `${slug}: ${href}`);
        if (hash && hash !== "#text") assert.ok(page.includes(`id="${decodeURIComponent(hash.slice(1))}"`), `${slug}: ${href}`);
      }
    }
  }
});

test("a link to a Lean proof names one version of the library and the line of the theorem, so that it cannot come to say something else", () => {
  const links = [...html].flatMap(([slug, text]) => [...text.matchAll(/href="(https:\/\/github\.com\/TonyXTYan\/physlib_\w+\/[^"]+)"/g)].map((m) => [slug, m[1]]));
  assert.ok(links.length > 50);
  for (const [slug, href] of links) assert.match(href, /\/physlib_\w+\/blob\/[0-9a-f]{40}\/[\w/]+\.lean#L\d+$/, slug);
  const pins = new Map();
  for (const [, href] of links) {
    const [, library, sha] = href.match(/(physlib_\w+)\/blob\/(\w+)/);
    if (pins.has(library)) assert.equal(sha, pins.get(library), library);
    pins.set(library, sha);
  }
  assert.deepEqual([...pins.keys()].sort(), ["physlib_ColdAtoms", "physlib_QuantumMechanics", "physlib_QuantumOptics"]);
});

test("no Markdown or LaTeX is left in the words, and nothing is undefined", () => {
  for (const [slug, text] of html) {
    const words = text.replace(/<(pre|script|annotation|code)[\s\S]*?<\/\1>/g, "").replace(/<[^>]*>/g, "");
    assert.doesNotMatch(words, /\$|\*\*|\]\(|```|\\[a-z]+|undefined|\[object/, slug);
    assert.equal(text.match(/<h1>/g).length, 1, slug);
  }
});

test("GitHub shows every formula in the repository's Markdown as the pages do", () => {
  const files = execFileSync("git", ["ls-files", "*.md"], { cwd: root, encoding: "utf8" }).trim().split("\n");
  assert.ok(files.length > 25);
  for (const file of files) assert.deepEqual(trouble(readFileSync(join(root, file), "utf8")), [], file);
  for (const fine of ["$x$ and $\\hbar\\omega$, $`x\\,dx`$.", "```math\nx\\,dx\n```", "`$x\\,dx$`", "```sh\necho $$ $x\\,$\n```", "costs $5 or $6", "($`f(x)`$)", "```math\n a\n\\\\ b\n```"]) assert.deepEqual(trouble(fine), [], fine);
  for (const wrong of ["$x\\,dx$", "a $\\{x\\}$ b", "$$\nx\n$$", "$c/$MeV", "2$x$", "($f(x)$)", "$\\texttt{a}_b$", "$\\psi^*(x) \\psi^*$", "$\\texttt{a\\_b}$", "```math\na \\\\\nb\n```", "$\\mathcal L$", "```math\n\\mathcal L\n```", "* a\n\n  ```math\n  b\n  ```"]) assert.equal(trouble(wrong).length, 1, wrong);
  const page = read(pages.find((p) => p.slug === "feedback")).body;
  assert.match(page, /<div class="maths"><math[^>]* display="block"/);
  assert.doesNotMatch(page, /data-lang=""><code>[^<]*\\frac/);
  assert.match(html.get("api"), /<li>(?:(?!<\/li>)[\s\S])*<div class="maths"><math[^>]* display="block"/, "a paragraph that is only a formula, in a list");
});

/** Where the links of some Markdown lead, but for those in blocks of code. */
const linksIn = (text) => [...text.replace(/^ *```[\s\S]*?^ *```$/gm, "").matchAll(/\]\(([^()\s]+)\)/g)].map((m) => m[1]);

test("every page is there as Markdown too, whose links lead on, and llms.txt has them all", () => {
  const list = readFileSync(join(out, "llms.txt"), "utf8");
  assert.doesNotMatch(list, /undefined|\[object|&#|<\/?(a|b|code|em|i|math|span|strong)\b/);
  for (const page of pages) {
    const text = readFileSync(join(out, mdOf(page)), "utf8");
    assert.ok(text.startsWith("# ") && !text.includes("<!-- every demo"), page.slug);
    assert.ok(html.get(page.slug).includes(`<link rel="alternate" type="text/markdown" href="${page.slug ? "../" : ""}${mdOf(page)}"`), page.slug);
    assert.equal(list.split(`](https://tonyxtyan.github.io/QMKit/docs/${mdOf(page)}): `).length, 2, `${page.slug} in the list`);
    for (const href of linksIn(text)) {
      if (/^(https:|#)/.test(href)) continue;
      assert.ok(existsSync(join(out, href.split("#")[0])), `${mdOf(page)}: ${href}`);
    }
    assert.deepEqual(text.match(/\$[^$\n]+\$|```math[\s\S]*?```/g), readFileSync(join(root, page.file), "utf8").replace(LIST, settings).match(/\$[^$\n]+\$|```math[\s\S]*?```/g), `${page.slug}: the same LaTeX`);
  }
});

test("a link to a heading that went to another page leads there", () => {
  for (const [slug, headings] of Object.entries(MOVED)) {
    const script = /<script>\n(\{\n  const to = [\s\S]*?\n\})\n<\/script>\n<\/head>/.exec(html.get(slug))[1];
    const sent = (hash) => {
      let to = null;
      new Function("location", script)({ hash, replace: (address) => (to = address) });
      return to;
    };
    assert.equal(sent(""), null);
    for (const [old, now] of Object.entries(headings)) {
      assert.ok(!html.get(slug).includes(`id="${old}"`), `${old} is still on its page`);
      const [page, id] = now.split("/#");
      assert.ok(html.get(page).includes(`id="${id}"`), now);
      assert.equal(sent(`#${old}`), `../${now}`);
    }
  }
});

test("a link between files of the repository leads to one that is there", () => {
  const files = execFileSync("git", ["ls-files", "*.md"], { cwd: root, encoding: "utf8" }).trim().split("\n");
  for (const file of files) for (const href of linksIn(readFileSync(join(root, file), "utf8"))) {
    if (!/^(https?:|#)/.test(href)) assert.ok(existsSync(join(root, dirname(file), href.split("#")[0])), `${file}: ${href}`);
  }
});

test("each demo that has a module is linked from the page that explains it", () => {
  const linked = new Set([...html.values()].flatMap((text) => [...text.matchAll(/demo\/([\w-]+)\//g)].map((m) => m[1])));
  for (const name of ["path-integral", "eraser", "bell", "hong-ou-mandel", "ghost", "cat", "reference-frames", "bloch", "zeno", "bloch-oscillations",
    "hanbury-brown-twiss", "stern-gerlach", "squeezing", "condensate", "fermi-sea", "grover", "shor", "ion-gate", "teleportation", "hydrogen", "bragg", "superposed-bragg"]) assert.ok(linked.has(name), name);
});

test("every demo's page links to a heading of these pages by its words, and says that it is about the demo only where it is", () => {
  assert.deepEqual([...guided].sort(), demos.map((d) => d.name).sort());
  for (const name of guided) {
    const { to, heading, near } = guideOf(name);
    const [slug, id] = to.split("/#");
    const page = all.find((p) => p.slug === slug.replace("/", ""));
    assert.ok(page, to);
    assert.equal(plain(page.headings.find((h) => (id ? h.id === id : h.depth === 1))?.html ?? ""), heading, to);
    if (near) assert.ok(!page.body.includes(`demo/${name}/`), `${to} is about ${name}, so it is more than close`);
  }
});

test("what a lab says of itself links only to headings that are there", () => {
  for (const { name, notes } of demos) for (const [title, , more] of notes) {
    if (!more) continue;
    const [slug, id] = more.split("/#");
    assert.ok(all.find((p) => p.slug === slug)?.headings.some((h) => h.id === id), `${name}, ${title}: ${more}`);
  }
});

test("headings are named as GitHub names them, and a link to a missing one stops the build", () => {
  assert.equal(anchor("4. Wells, barriers, steps"), "4-wells-barriers-steps");
  assert.equal(anchor("`Grid` (1D)".replaceAll("`", "")), "grid-1d");
  const page = read(pages[1]);
  assert.throws(() => check([...all.filter((p) => p.slug !== page.slug), { ...page, links: [["api", "nowhere"]] }]), /no heading #nowhere/);
});

test("every example with an answer in Python has it in Julia and the Wolfram Language too, one tab beside the other", () => {
  for (const { slug, file } of pages.filter((p) => ["Start", "Guide", "Physics"].includes(p.group))) {
    const blocks = [...html.get(slug).matchAll(/<pre data-lang="([^"]*)"><code>([\s\S]*?)<\/code>/g)].map(([, lang, code]) => ({ lang, code }));
    blocks.forEach(({ lang, code }, i) => {
      if (lang !== "Python" || code.includes("IFrame")) return;
      const rest = blocks.slice(i + 1).map((b) => b.lang);
      if (rest[0] === "JavaScript") rest.shift();
      assert.deepEqual(rest.slice(0, 2), ["Julia", "Wolfram"], `${file}: ${code.slice(0, 80)}`);
    });
  }
  assert.match(html.get("computing"), /quot;QMKit|QMKit`&#34;/);
  assert.match(html.get("computing"), /<i>\(\* 25 \*\)<\/i>/);
});

test("a command for the shell is a step and never one tab among languages", () => {
  for (const [slug, text] of html) {
    for (const [box] of text.matchAll(/<div class="tabs">[\s\S]*?<\/div>/g)) assert.ok(!box.includes('data-lang="Shell"'), slug);
  }
});

test("neighbouring blocks in different languages share a row of tabs, and others stay apart", () => {
  const block = (lang) => `<pre data-lang="${lang}"><code>x</code></pre>\n`;
  assert.equal(tabs(block("Python") + block("JavaScript")).match(/class="tabs"/g).length, 1);
  assert.doesNotMatch(tabs(`${block("Python")}<p>and</p>\n${block("JavaScript")}`), /tabs/);
  assert.doesNotMatch(tabs(block("Python") + block("Python")), /tabs/);
  assert.equal(tabs(`${block("TOML")}<p>and</p>\n${block("Python")}${block("JavaScript")}`).indexOf('<div class="tabs">') > 0, true);
});
