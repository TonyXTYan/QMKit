// The labs were at demo/<name>/ until January 2027, and links to them are on other pages, in slides and in messages. Each goes on to lab/<name>/ with its settings,
// and a lab that somebody kept for use without a network moves too: tools/moved.js.
//
//     node --test tests/js/moved.test.mjs

import { after, before, test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, readdirSync, rmSync, statSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import vm from "node:vm";
import { demos } from "../../demos/index.js";
import { PAGES } from "../../tools/pages.mjs";

const root = fileURLToPath(new URL("../..", import.meta.url)), SITE = "https://tonyxtyan.github.io/QMKit/";
let folder, site, old;
before(() => {
  folder = mkdtempSync(join(tmpdir(), "qmkit-moved-"));
  [site, old] = ["now", "then"].map((name) => join(folder, name));
  execFileSync("bash", [join(root, "tools/build_gallery.sh"), join(site, "lab"), join(site, "demos"), site, join(site, "demo")], { stdio: "ignore" });
  // The site as it was: the same labs at demo/, and the worker of the shared pages alone.
  execFileSync("bash", [join(root, "tools/build_gallery.sh"), join(old, "demo"), join(old, "demos"), old], { stdio: "ignore" });
});
after(() => rmSync(folder, { recursive: true, force: true }));

/** Where a page sends a visitor who came to this address, as a whole address. */
const sent = (path, more) => {
  const html = readFileSync(join(site, path, "index.html"), "utf8"), at = new URL(path + more, SITE);
  let to = null;
  for (const [, script] of html.matchAll(/<script>([\s\S]*?)<\/script>/g)) vm.runInNewContext(script, { location: { search: at.search, hash: at.hash, replace: (it) => (to = new URL(it, at).href) } });
  return to;
};

test("every old address goes on to a page that is there, with what follows ? and #", () => {
  const all = [...[...demos, ...PAGES].map(({ name }) => name), ...demos.map(({ name }) => `${name}/explained`)];
  const more = "?separation=8&time=0.4&theme=light&label=a%20%26%20b#limits";
  for (const name of all) {
    assert.equal(sent(`demo/${name}/`, more), `${SITE}lab/${name}/${more}`);
    assert.equal(sent(`demo/${name}/`, ""), `${SITE}lab/${name}/`);
    assert.ok(existsSync(join(site, "lab", name, "index.html")), name);
    const html = readFileSync(join(site, "demo", name, "index.html"), "utf8");
    const leads = (pattern) => new URL(pattern.exec(html)[1], `${SITE}demo/${name}/`).href;
    for (const pattern of [/<a href="([^"]+)"/, /<link rel="canonical" href="([^"]+)"/, /<noscript><meta http-equiv="refresh" content="0;url=([^"]+)"/]) assert.equal(leads(pattern), `${SITE}lab/${name}/`);
  }
  const has = readdirSync(join(site, "demo"), { recursive: true }).filter((it) => it.endsWith("index.html")).length;
  assert.equal(has, all.length + 1, "and nothing else is there but the way to the grid");
  const pictures = (folder) => readdirSync(join(folder, "thumbs")).filter((it) => it.endsWith(".webp"));
  assert.deepEqual(pictures(join(site, "demo")), pictures(join(site, "lab")), "the still pictures are at both, for a page that is open or on another site");
  for (const from of ["demo/", "demos/"]) {
    assert.equal(sent(from, "#bell"), `${SITE}lab/bell/`);
    assert.equal(sent(from, "?filter=game#labs"), `${SITE}?filter=game#labs`);
  }
});

test("nothing on the site or in the repository leads to an old address", () => {
  const files = readdirSync(site, { recursive: true }).filter((it) => /\.(html|js|css|txt|svg)$/.test(it) && !/^(demo|demos|sw\.js)\b/.test(it));
  assert.ok(files.length > 300);
  for (const file of files) assert.doesNotMatch(readFileSync(join(site, file), "utf8"), /(?:["'`(/]|^)demo\/[\w$]/m, file);
  const found = execFileSync("git", ["-C", root, "grep", "-lI", "QMKit/demo/"], { encoding: "utf8" }).trim().split("\n");
  assert.deepEqual(found.filter((it) => !["tests/js/moved.test.mjs", "tools/film_page.mjs"].includes(it)), []);
});

const AT = "https://kits.example/Kit/";
const TYPES = { js: "text/javascript", css: "text/css", html: "text/html", svg: "image/svg+xml", webp: "image/webp", wasm: "application/wasm" };
/** A browser that keeps labs: the worker of whichever site is published, over one store that outlives it. */
function visitor() {
  const its = new Map(), address = (it) => it.url ?? String(it);
  const store = {
    match: async (it) => its.get(address(it))?.clone(), put: async (it, answer) => void its.set(address(it), answer),
    keys: async () => [...its.keys()].map((url) => ({ url })), delete: async (it) => its.delete(address(it)),
  };
  const me = { site: null, online: true, fault: null, heard: {} };
  const fetch = async (it) => {
    if (!me.online) throw new TypeError("no network");
    const url = address(it), fault = me.fault?.(url.slice(AT.length));
    if (fault) return fault;
    if (!url.startsWith(AT)) return new Response("", { headers: { "content-type": "text/css" } });
    const file = join(me.site, url.slice(AT.length).replace(/[?#].*$/, "").replace(/(^|\/)$/, "$1index.html"));
    if (!existsSync(file) || !statSync(file).isFile()) return new Response("", { status: 404 });
    return new Response(readFileSync(file), { headers: { "content-type": TYPES[/\.(\w+)$/.exec(file)?.[1]] ?? "application/octet-stream" } });
  };
  /** Takes the worker of this site. */
  me.work = (from) => {
    me.heard = {};
    const self = { registration: { scope: AT }, clients: { matchAll: async () => [] }, addEventListener: (type, f) => (me.heard[type] = f) };
    vm.runInNewContext(readFileSync(join(from, "sw.js"), "utf8"), { self, caches: { open: async () => store }, fetch, URL, Response, Promise, Set, Map, setTimeout: (f, ms) => setTimeout(f, ms / 100), clearTimeout });
  };
  /** What offline.js asks for on a page of this site, or of the one that it was opened from. */
  me.keep = async (...pages) => {
    const all = [], waits = [], marks = [...new Set([...readFileSync(join(me.from ?? me.site, "index.html"), "utf8").matchAll(/[?&]v=([0-9a-f]{10})\b/g)].map(([, it]) => it))];
    me.heard.message({ data: { keep: pages.map((page) => AT + page), marks }, ports: [{ postMessage: (it) => all.push(it) }], waitUntil: (it) => waits.push(it) });
    await Promise.all(waits);
    return all.at(-1).pages.map((url) => url.slice(AT.length)).sort();
  };
  /** Opens an address and follows where it is sent on: the address at the end, and the page, or null where none comes. */
  me.open = async (path) => {
    for (let url = AT + path, i = 0; i < 5; i++) {
      let answer;
      me.heard.fetch({ request: { url, method: "GET", mode: "navigate", headers: new Headers() }, respondWith: (it) => (answer = it) });
      answer = await Promise.resolve(answer).catch(() => null);
      if (!answer) return [url.slice(AT.length), null];
      if (!answer.headers.get("location")) return [url.slice(AT.length), await answer.text()];
      url = answer.headers.get("location");
    }
    assert.fail(`${path} goes round in circles`);
  };
  me.has = (path) => its.has(AT + path);
  me.names = () => [...its.keys()].map((url) => url.slice(AT.length));
  me.text = async (path) => (await its.get(AT + path).clone().text());
  return me;
}
const keeper = async () => {
  const me = visitor();
  me.site = old;
  me.work(old);
  assert.deepEqual(await me.keep("demo/bell/", "demo/cat/", ""), ["", "demo/bell/", "demo/bell/explained/", "demo/cat/", "demo/cat/explained/"]);
  return me;
};

test("labs that were kept move to their new addresses, whole, and nothing stays at the old ones", async () => {
  const me = await keeper();
  me.site = site;
  me.work(site);
  assert.deepEqual(await me.keep("lab/bell/"), ["", "lab/bell/", "lab/bell/explained/", "lab/cat/", "lab/cat/explained/"]);
  assert.deepEqual(me.names().filter((it) => it.startsWith("demo/")), []);
  for (const page of ["", "lab/cat/"]) { // the front page too has the styles, scripts and pictures of the new place
    const needs = [...(await me.text(page)).matchAll(/<(?:link rel="stylesheet"|script|img)[^>]* (?:href|src)="(?!https?:|data:)([^"]+)"/g)].map(([, it]) => new URL(it, AT + page).href.slice(AT.length));
    assert.ok(needs.length > 2 && needs.every((it) => it.startsWith("lab/") || it.startsWith("xr/")), page);
    for (const it of needs.filter((it) => it.startsWith("lab/"))) assert.ok(me.has(it), `${page} has ${it}`);
  }
  me.online = false;
  const [path, text] = await me.open("demo/cat/?size=3");
  assert.equal(path, "lab/cat/?size=3", "an old address finds it without a network");
  assert.match(text, /<body data-demo="cat">/);
});

test("a front page that could not be fetched anew keeps its style and pictures", async () => {
  const me = await keeper();
  me.site = site;
  me.work(site);
  me.fault = (path) => (path === "" ? new Response("", { status: 503 }) : null);
  await me.keep("lab/bell/");
  const needs = () => [...new Set(me.names().filter((it) => /^demo\/(style\.css|thumbs)/.test(it)))];
  assert.ok(needs().length > demos.length);
  me.fault = null;
  await me.keep("lab/bell/");
  assert.deepEqual(needs(), []);
});

test("a page from before the move that is still open keeps the pictures that it has not asked for yet", async () => {
  const me = await keeper();
  me.site = site;
  me.work(site);
  me.from = old; // it came from what was kept, and then the network was there again
  assert.ok((await me.keep("")).includes("lab/bell/"));
  assert.ok(demos.every(({ name }) => !me.has(`lab/thumbs/${name}.webp`) || me.has(`demo/thumbs/${name}.webp`)));
  assert.ok(me.names().filter((it) => /^demo\/(style\.css|thumbs)/.test(it)).length > demos.length);
  me.from = null;
  await me.keep("");
  assert.deepEqual(me.names().filter((it) => it.startsWith("demo/")), []);
});

test("a visit to the front page alone moves them too", async () => {
  const me = await keeper();
  me.site = site;
  me.work(site);
  assert.deepEqual(await me.keep(""), ["", "lab/bell/", "lab/bell/explained/", "lab/cat/", "lab/cat/explained/"]);
});

test("the worker from before the move, which is there for one more visit, leaves a kept lab as it is", async () => {
  const me = await keeper();
  me.site = site;
  assert.deepEqual(await me.keep("lab/bell/"), ["", "demo/bell/", "demo/bell/explained/", "demo/cat/", "demo/cat/explained/", "lab/bell/", "lab/bell/explained/"]);
  me.online = false;
  const [path, text] = await me.open("demo/cat/");
  assert.equal(path, "demo/cat/");
  assert.match(text, /<body data-demo="cat">/);
  for (const file of ["main", "cat"]) assert.ok(me.names().some((it) => it.startsWith(`demo/${file}.js?v=`)), "with its scripts");
  me.work(site);
  assert.match((await me.open("lab/cat/"))[1], /<body data-demo="cat">/, "and the new worker finds it from the new address, before it has moved");
  me.online = true;
  const faults = [async () => new Response("", { status: 503 }), async () => { throw new TypeError("no network"); }, () => new Promise(() => {})];
  for (const fault of faults) for (const where of [/^/, /^lab\//]) { // all of the site, or the new address alone, while the page at the old one that goes on to it is there
    me.fault = (path) => (where.test(path) ? fault() : null);
    const [at, its] = await me.open("lab/cat/?size=3");
    assert.equal(at, "demo/cat/?size=3");
    assert.match(its, /<body data-demo="cat">/, "nor does it wait for a network that gives nothing");
  }
  me.fault = null;
  assert.ok((await me.keep("lab/bell/")).includes("lab/cat/"));
  assert.ok(!me.has("demo/cat/"));
});

test("where the network fails on the way, the old one stays", async () => {
  const me = await keeper();
  me.work(site);
  me.online = false;
  assert.ok((await me.keep("demo/cat/")).includes("demo/cat/"));
  assert.match((await me.open("demo/cat/"))[1], /<body data-demo="cat">/);
  assert.equal((await me.open("lab/pool/"))[1], null, "a lab that was never kept is not there");
  me.online = true;
  me.site = site;
  const [path, text] = await me.open("demo/cat/");
  assert.equal(path, "demo/cat/");
  assert.match(text, /location\.replace\("\.\.\/\.\.\/lab\/cat\/"/, "with a network the old address goes on as for everybody else");
});
