// The built site in real browsers: Chromium as wide as a desktop, and WebKit, which is the engine of Safari, as wide as a phone. It fails on any error in the console, on
// anything that doesn't load, on a page wider than its screen, on a lab whose picture stays empty, and where a hand or a button doesn't do what it says.
//
//     node tests/browsers.mjs SITE SHOTS [name …]     SITE is what tools/build_site.sh wrote, SHOTS a folder for pictures of every page, and the names pick a few labs
//
// Needs Playwright, which CI installs: `PLAYWRIGHT_AT` is the folder that has it. GitHub's computers have no graphics card, so how fast a lab runs says nothing here.

import assert from "node:assert/strict";
import { createServer } from "node:http";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, statSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { extname, join, resolve } from "node:path";
import { demos } from "../demos/all.js";
import { reach } from "../tools/pages/reach.mjs";

const AT = "/QMKit/", LAB = (name) => `lab/${name}/`;
/** One lab that a stroke over its middle changes, one that plays by itself, and one with numbers of its own units in its picture: for what the page does on every lab. */
const [HAND, PLAYS, KEEPS] = ["bloch", "bloch", "hofstadter"];

const [site, shots, ...some] = process.argv.slice(2);
if (!shots) throw new Error("usage: node tests/browsers.mjs SITE SHOTS [name …]");
mkdirSync(shots, { recursive: true });
const playwright = createRequire(join(resolve(process.env.PLAYWRIGHT_AT ?? "."), "x.js"))("playwright");
const names = demos.map(({ name }) => name).filter((name) => !some.length || some.includes(name));

const TYPES = { ".html": "text/html", ".js": "text/javascript", ".mjs": "text/javascript", ".json": "application/json", ".css": "text/css", ".svg": "image/svg+xml", ".wasm": "application/wasm", ".webp": "image/webp", ".jpg": "image/jpeg", ".png": "image/png", ".mp4": "video/mp4", ".woff2": "font/woff2", ".txt": "text/plain", ".md": "text/markdown" };
/** Serves the site. `as(path)` may send another file for an address, or none for a computer that doesn't answer, and may change the words in it. */
const serve = async (as = (path) => ({ path })) => {
  const server = createServer(async (ask, answer) => {
    const it = as(decodeURIComponent(new URL(ask.url, "http://x").pathname));
    if (!it) return ask.socket.destroy();
    const { path, whole, change } = it;
    if (it.slow) await wait(it.slow);
    if (it.none) return answer.writeHead(404).end();
    let file = path.startsWith(AT) && !path.includes("..") ? join(site, path.slice(AT.length)) : "";
    if (whole) return answer.writeHead(200, { "content-type": TYPES[extname(path)] }).end(whole);
    if (file && existsSync(file) && statSync(file).isDirectory()) file = join(file, "index.html");
    if (!file || !existsSync(file)) return answer.writeHead(path === "/favicon.ico" ? 204 : 404).end();
    let all = readFileSync(file);
    if (change && /^\.(?:html|js|mjs|css)$/.test(extname(file))) all = Buffer.from(change(all.toString()));
    const head = { "content-type": TYPES[extname(file)] ?? "application/octet-stream", "accept-ranges": "bytes" };
    const part = /^bytes=(\d+)-(\d*)$/.exec(ask.headers.range ?? ""); // WebKit asks for films in parts
    if (!part) return answer.writeHead(200, { ...head, "content-length": all.length }).end(all);
    const [from, to] = [+part[1], part[2] ? Math.min(+part[2], all.length - 1) : all.length - 1];
    answer.writeHead(206, { ...head, "content-range": `bytes ${from}-${to}/${all.length}`, "content-length": to - from + 1 }).end(all.subarray(from, to + 1));
  });
  await new Promise((done) => server.listen(0, "127.0.0.1", done));
  return { server, base: `http://127.0.0.1:${server.address().port}${AT}` };
};
const { server, base } = await serve();

const wait = (ms) => new Promise((done) => setTimeout(done, ms));
/** Waits until something is so, and fails with these words if it never is. */
async function until(is, words, ms = 20000) {
  for (const from = Date.now(); Date.now() - from < ms; await wait(100)) if (await is()) return;
  assert.fail(typeof words === "function" ? await words() : words);
}
/** How many colours a picture has on the screen, told from a small copy, whatever drew it. */
const colours = async (page, shot) => page.evaluate(async (url) => {
  const image = new Image();
  image.src = url;
  await image.decode();
  const it = document.createElement("canvas"), [w, h] = [it.width, it.height] = [160, 100], c = it.getContext("2d");
  c.drawImage(image, 0, 0, w, h);
  const { data } = c.getImageData(0, 0, w, h), all = new Set();
  for (let i = 0; i < data.length; i += 4) all.add((data[i] >> 3) << 10 | (data[i + 1] >> 3) << 5 | data[i + 2] >> 3);
  return all.size;
}, `data:image/png;base64,${shot.toString("base64")}`);

const trouble = [];
/** The labs were at demo/<name>/ until January 2027. Somebody kept one there for a time without a network, and comes back once the site has moved: the lab, the front page and the old
 *  address all open again, with the network and then without. The site from before is this one with the old addresses, other marks and the worker that it had. */
async function moved(browser, { n = 0, lowest, drawn, say }) {
  const from = Date.now(), old = `demo/${HAND}/`, now = LAB(HAND);
  const before = (text) => text.replace(/\blab\//g, "demo/").replace(/([?&]v=)([0-9a-f]{10})\b/g, (_, v, mark) => v + [...mark].reverse().join(""));
  let time = "before"; // then "moved", while the browser has not looked for the new worker yet, "since", and "away" for no network
  const diary = [], t0 = Date.now(), note = (w) => diary.push(`${((Date.now() - t0) / 1000).toFixed(2)} ${w}`);
  const { server: its, base: home } = await serve((path) => {
    if (path.includes("said/")) { note(`${path.split("/").at(-2)} worker hears keep`); return { path, none: true }; }
    if (time === "since" && /thumbs|files.json/.test(path)) note(`server is asked for ${path.slice(AT.length)}`);
    if (path.endsWith("sw.js") || path.endsWith("bloch/")) note(`asked for ${path.slice(AT.length)} ${time}`);
    if (time === "away") return null;
    if (path === `${AT}sw.js` && time !== "since") return { path, whole: readFileSync(new URL("../tools/pages/worker.js", import.meta.url), "utf8") + `\nself.addEventListener("message", (e) => { if (e.data?.who) e.ports[0].postMessage("old"); if (e.data?.keep) fetch(SCOPE + "said/old/" + Date.now()); });` };
    if (time !== "before") {
      const E = process.env, slow = /lab\/thumbs\/.*webp$/.test(path) ? +(E.SLOW ?? 0) : 0;
      if (path === `${AT}sw.js`) return { path, change: (text) => {
        const cut = (a, b) => { if (!text.includes(a)) throw new Error(`nothing to break: ${a}`); return text.replace(a, b); };
        if (E.BREAK === "plain-worker") return readFileSync(new URL("../tools/pages/worker.js", import.meta.url), "utf8") + "\n// other";
        if (E.BREAK === "old-stays") return cut("await (await open()).delete(it);", "");
        if (E.BREAK === "never-takes-over") return cut("self.skipWaiting()", "0");
        if (E.BREAK === "no-way-on-offline") return cut("if (to && (await kept(to))) return Response.redirect(to);", "");
        return `${text}
self.addEventListener("message", (e) => { if (e.data?.who) e.ports[0].postMessage("new"); if (e.data?.keep) fetch(SCOPE + "said/new/" + Date.now()); });`;
      } };
      if (E.BREAK === "lab-script-gone" && path === `${AT}lab/bloch.js`) return { path, none: true };
      if (E.BREAK === "no-forwarding" && path.startsWith(`${AT}demo/bloch/`)) return { path, none: true };
      if (E.BUTTON && path === AT) return { path, change: (text) => {
        const from = "const worker = (await navigator.serviceWorker.ready).active;";
        if (!text.includes(from)) throw new Error("nothing to mend");
        return text.replace(from, "const its = await navigator.serviceWorker.ready;").replaceAll("worker.postMessage(", "its.active.postMessage(");
      } };
      return { path, slow };
    }
    if (path === `${AT}files.json`) return { path: `${AT}not-yet` }; // it had no list of sums
    return { path: path.replace(`${AT}demo/`, `${AT}lab/`), change: before };
  });
  const context = await browser.newContext({ viewport: { width: 1280, height: 860 }, colorScheme: "dark" }), page = await context.newPage(), wrong = [], been = [];
  const open = new Map(), short = (r) => `${r.serviceWorker() ? "by a worker: " : ""}${r.url().replace(home, "")}`;
  context.on("request", (r) => { open.set(r, ((Date.now() - t0) / 1000).toFixed(2)); });
  for (const end of ["requestfinished", "requestfailed"]) context.on(end, (r) => { if (time === "since" && /thumbs|files.json/.test(r.url())) note(`${end} ${short(r)} begun ${open.get(r)}`); open.delete(r); });
  page.on("pageerror", (e) => wrong.push(`error: ${e.message}`));
  page.on("framenavigated", (frame) => been.push(frame.url().replace(home, "")));
  const kept = () => page.evaluate(async () => (await Promise.all((await caches.keys()).filter((name) => name.startsWith("physics-kits-offline ")).map(async (name) => (await (await caches.open(name)).keys()).map(({ url }) => url)))).flat()).then((all) => all.map((url) => url.replace(home, "")));
  const at = () => page.url().replace(home, "").replace(/[?#].*$/, "");
  const go = async (path) => { been.length = 0; await page.goto(home + path, { waitUntil: "load" }); };
  const keeps = (is, words) => until(async () => is(await kept().catch(() => [])), async () => `${words}: ${(await kept()).join(" ")}`, 45000);
  /** Waits until the worker that the site has now is the one at work. The one from before stays until it has done what it was asked, such as the front page with all its pictures, and hears what a page sends until then. */
  const renewed = async () => {
    await page.evaluate(async () => { await (await navigator.serviceWorker.getRegistration()).update(); }); // after this the browser surely knows of the new one
    await until(() => page.evaluate(async () => {
      const { installing, waiting, active } = await navigator.serviceWorker.getRegistration();
      return !installing && !waiting && active?.state === "activated";
    }), "the new worker takes over", 45000);
  };
  const front = async () => {
    await go("");
    await page.locator("#labs .card").first().waitFor();
    assert.ok(await page.evaluate(() => [...document.styleSheets].some(({ href }) => href?.startsWith(location.origin))), "the front page has its style");
  };
  try {
    await page.addInitScript(lowest);
    page.on("console", (m) => m.text().startsWith("POST") && note(m.text()));
    await page.addInitScript(() => { const was = ServiceWorker.prototype.postMessage; ServiceWorker.prototype.postMessage = function (m, ...rest) { if (m?.keep) { console.log(`POST keep to a worker that is ${this.state}`); this.addEventListener("statechange", () => console.log(`POST that worker is now ${this.state}`)); } return was.call(this, m, ...rest); }; navigator.serviceWorker?.addEventListener("controllerchange", () => console.log("POST the page has another worker")); });
    await go(old);
    await drawn(page);
    await keeps((all) => all.includes(old), "the lab is kept at its old address");
    await front();
    await keeps((all) => all.includes(""), "and the front page with it");
    assert.ok((await kept()).every((url) => !/^lab\//.test(url)), "nothing is at the new address yet");

    time = "since";
    if (process.env.PROBE) {
      await go("");
      await wait(+process.env.PROBE);
      const s1 = await page.evaluate(async () => { const { installing, waiting, active } = await navigator.serviceWorker.getRegistration(); const who = (it) => it ? new Promise((done) => { const c = new MessageChannel(); c.port1.onmessage = ({ data }) => done(`${data} ${it.state}`); it.postMessage({ who: 1 }, [c.port2]); setTimeout(() => done(`? ${it.state}`), 2000); }) : "-"; return `installing ${installing?.state ?? "-"}, waiting ${waiting?.state ?? "-"}, active ${await who(active)}`; });
      await renewed();
      const words = () => page.evaluate(() => { const b = document.querySelector(".kits .keep"); return `${b.hidden ? "hidden" : b.disabled ? "greyed" : "ready"} | ${document.querySelector(".kits .kept").textContent}`; });
      const all = [`at ${process.env.PROBE} ms ${s1}`, `before: ${await words()}`];
      await page.evaluate(() => document.querySelector(".kits .keep").click());
      for (let i = 0; i < 40; i++) { await wait(1000); const it = await words(); if (all.at(-1) !== it) all.push(it); }
      await go("");
      await wait(2500);
      all.push(`after a reload: ${await words()}`);
      await page.evaluate(() => document.querySelector(".kits .keep").click());
      await wait(15000);
      all.push(`and pressed again: ${await words()}`);
      throw new Error(`PROBE ${all.join("\n        ")}`);
    }
    await go(`${old}?from=before`);
    await until(() => at() === now, () => `the old address goes on to the new one: ${been.join(" ")}`);
    assert.ok(been.includes(`${now}?from=before`), `with its settings: ${been.join(" ")}`);
    await drawn(page);
    time = "since"; // only now, since a worker that changes just as a page opens can leave it waiting for its files
    await renewed();
    const at1 = await page.evaluate(async () => { const { installing, waiting, active } = await navigator.serviceWorker.getRegistration(); const who = (it) => it ? new Promise((done) => { const c = new MessageChannel(); c.port1.onmessage = ({ data }) => done(`${data} ${it.state}`); it.postMessage({ who: 1 }, [c.port2]); setTimeout(() => done(`? ${it.state}`), 2000); }) : "-"; return `installing ${installing?.state ?? "-"}, waiting ${waiting?.state ?? "-"}, active ${await who(active)}`; });
    if (process.env.STATES) console.log(`  run ${n}: at the second visit ${at1}`);
    await go(now); // the new worker has the page from here on
    await keeps((all) => all.includes(now), "the lab is kept at its new address");
    await keeps((all) => !all.some((url) => url.startsWith("demo/")), "and nothing is left at the old one");

    time = "away";
    await go(now);
    await drawn(page);
    await go(old);
    await until(() => at() === now, () => `without a network the old address goes on too: ${been.join(" ")}`);
    await drawn(page);
    await front();
  } catch (e) { wrong.push(e.message); }
  if (wrong.length && time === "since") {
    for (const [r, at] of open) note(`STILL OPEN since ${at}: ${short(r)}`);
    note(await Promise.race([wait(3000).then(() => "no answer from the page"), page.evaluate(() => JSON.stringify({ at: location.pathname, state: document.readyState, drawn: !!document.querySelector(".demo .stage canvas"), images: [...document.images].filter((it) => !it.complete).map((it) => `${it.src} ${it.loading}`), fonts: document.fonts.status })).catch((e) => e.message)]));
  }
  if (wrong.length || process.env.DIARY) console.log(`  run ${n} diary:\n        ${diary.join("\n        ")}`);
  if (process.env.HEAL && wrong.length && time === "since") {
    const tell = [];
    try {
      time = "away";
      await go(now); await drawn(page);
      await go(old); await until(() => at() === now, "goes on"); await drawn(page); await front();
      tell.push("meanwhile the lab, its old address and the front page open without a network");
      time = "since";
      await go(now);
      await keeps((all) => all.includes(now) && !all.some((url) => url.startsWith("demo/")), "still there");
      tell.push("and the visit after clears the old address");
    } catch (e) { tell.push(`NOT HEALED ${e.message.slice(0, 300)}`); }
    console.log(`  run ${n}: ${tell.join(", ")}`);
  }
  await page.screenshot({ path: join(shots, "moved-desktop.png") }).catch(() => {});
  say(`${wrong.length ? "✗" : "✓"} moved, ${((Date.now() - from) / 1000).toFixed(1)} s${wrong.map((w) => `\n      ${w}`).join("")}`);
  trouble.push(...wrong);
  await context.close();
  its.close();
  return wrong;
}
/** What a visitor downloads: the whole front page and a lab, then again once the browser's own ten minutes are over, and again after the site was built once more, which changes the version in every
 *  address of a script and the time of every file, and no picture. It answers as GitHub Pages does. The second and third visits may ask for pages and the list of sums alone. Beside it stands what a first
 *  visit takes where no worker may run. Chromium gives a window that forgets everything little room, so it has a folder of its own here. */
async function lasts(engine, browser, options, { lowest, drawn, say }) {
  const from = Date.now(), wrong = [], lab = LAB(HAND);
  let build = 1, sent = [];
  const back = (mark) => (build === 1 ? mark : [...mark].reverse().join(""));
  const later = (file, text) => {
    if (!file.endsWith("files.json")) return text.replace(/(\?v=)([0-9a-f]{10})\b/g, (_, v, mark) => v + back(mark));
    const { marks, files } = JSON.parse(text);
    return JSON.stringify({ marks: marks.map(back), files: Object.fromEntries(Object.entries(files).map(([name, it]) => [name, it.replace(/ (.+)/, (_, mark) => ` ${back(mark)}`)])) });
  };
  const its = createServer(async (ask, answer) => {
    if (ask.url.endsWith('sw.js')) await wait(+(process.env.SWSLOW ?? 0));
    let file = join(site, decodeURIComponent(new URL(ask.url, "http://x").pathname).slice(AT.length));
    if (existsSync(file) && statSync(file).isDirectory()) file = join(file, "index.html");
    if (!existsSync(file)) return answer.writeHead(404).end();
    let all = readFileSync(file);
    if (/^\.(?:html|js|css|json)$/.test(extname(file))) all = Buffer.from(later(file, all.toString()));
    const head = { "content-type": TYPES[extname(file)] ?? "application/octet-stream", "accept-ranges": "bytes", "cache-control": "max-age=0", etag: `"${build}-${all.length}"` };
    const part = /^bytes=(\d+)-(\d*)$/.exec(ask.headers.range ?? "");
    if (ask.headers["if-none-match"]?.includes(head.etag)) return answer.writeHead(304, head).end();
    const [a, b] = part ? [+part[1], part[2] ? Math.min(+part[2], all.length - 1) : all.length - 1] : [0, all.length - 1];
    sent.push([ask.url.slice(AT.length), b - a + 1, `${ask.headers.range ?? "all"}${ask.headers["if-none-match"] || ask.headers["if-range"] ? " if changed" : ""}`]);
    answer.writeHead(part ? 206 : 200, { ...head, ...(part && { "content-range": `bytes ${a}-${b}/${all.length}` }), "content-length": b - a + 1 }).end(all.subarray(a, b + 1));
  });
  await new Promise((done) => its.listen(0, "127.0.0.1", done));
  const home = `http://127.0.0.1:${its.address().port}${AT}`, folder = mkdtempSync(join(tmpdir(), "lasts-"));
  const context = engine === "chromium" ? await playwright[engine].launchPersistentContext(folder, { ...options, colorScheme: "dark" }) : await browser.newContext({ ...options, colorScheme: "dark" });
  await context.addInitScript(lowest);
  /** Waits until nothing was sent and nothing was stored for a while. */
  const quiet = async (page) => {
    const state = async () => `${sent.length} ${await page.evaluate(async () => (await Promise.all((await caches.keys()).map(async (name) => (await (await caches.open(name)).keys()).length))).join()).catch(() => "")}`;
    let same = 0;
    for (let was = "", n = 0; same < 4 && n < 80; n++, await wait(500)) { const now = await state(); same = now === was ? same + 1 : 0; was = now; }
    if (same < 4) wrong.push("files were still being sent or stored after 40 seconds");
  };
  const visit = async (where = context) => {
    sent = [];
    const page = await where.newPage();
    page.on("pageerror", (e) => wrong.push(`error: ${e.message}`));
    await page.goto(home, { waitUntil: "load" });
    await wait(2500); // by then the worker is there
    const films = await page.evaluate(async () => {
      const seen = new Set();
      for (let y = 0; y < document.documentElement.scrollHeight; y += innerHeight / 2) {
        scrollTo(0, y);
        await new Promise((done) => setTimeout(done, 150));
        for (const it of document.querySelectorAll("main video")) if (it.readyState >= 2) seen.add(it.currentSrc);
      }
      return seen.size;
    });
    await quiet(page);
    await page.goto(home + lab, { waitUntil: "load" });
    await drawn(page);
    await wait(2500);
    await quiet(page);
    const held = await page.evaluate(async () => Promise.all((await caches.keys()).map(async (name) => `${name.split(" ")[0].replace("physics-kits-", "")} ${(await (await caches.open(name)).keys()).length}`)));
    await page.close();
    const ends = {};
    for (const [url, n] of sent) { const end = /\.(\w+)(?:\?|$)/.exec(url)?.[1] ?? "html"; ends[end] ??= [0, 0]; ends[end][0] += n / 1e6; ends[end][1]++; }
    return { all: sent.map(([url]) => url), films: sent.filter(([url]) => url.includes(".mp4")).map(([url, n, how]) => `${/([^/]+)\?/.exec(url)?.[1] ?? url} ${n} ${how}`), says: `${sent.reduce((n, [, it]) => n + it / 1e6, 0).toFixed(2)} MB (${Object.entries(ends).map(([end, [n, times]]) => `${end} ${n.toFixed(2)} in ${times}`).join(", ")}), ${films} films play, holds ${held.join(" and ")}` };
  };
  try {
    const without = await browser.newContext({ ...options, colorScheme: "dark", serviceWorkers: "block" });
    await without.addInitScript(lowest);
    const bare = await visit(without);
    await without.close();
    const [first, second] = [await visit(), await visit()];
    build = 2;
    const third = await visit();
    say(`lasts: without the worker ${bare.says}\n      first ${first.says}\n      second ${second.says}\n      after a build ${third.says}`);
    for (const [when, { films }] of [["second", second], ["after a build", third]]) if (films.length) say(`      films ${when}: ${films.join(", ")}`);
    for (const [when, { all }] of [["on the second visit", second], ["after a build", third]])
      assert.deepEqual(all.filter((url) => !/(?:^|\/)(?:\?|$)|^(?:files\.json|sw\.js)/.test(url)), [], `${when} only pages are fetched, and the list of sums`);
  } catch (e) { wrong.push(e.message); }
  say(`${wrong.length ? "✗" : "✓"} lasts, ${((Date.now() - from) / 1000).toFixed(1)} s${wrong.map((w) => `\n      ${w}`).join("")}`);
  trouble.push(...wrong);
  await context.close();
  rmSync(folder, { recursive: true, force: true });
  its.close();
}
const SCREENS = [["chromium", "desktop", { viewport: { width: 1280, height: 860 } }], ["webkit", "phone", { ...playwright.devices["iPhone 13"], defaultBrowserType: undefined }]];
await Promise.all(SCREENS.map(async ([engine, screen, options]) => {
  const browser = await playwright[engine].launch(), lines = [];
  const say = (line) => { lines.push(line); console.log(`${engine}, ${screen}: ${line}`); };
  say(browser.version());
  // The computers that run this have no graphics card, and there Chromium takes up to ten times as long as WebKit for a cloud in 3D. So it has the labs on the lowest level of graphics, and WebKit as they open.
  const lowest = () => { try { localStorage.setItem("physics-kits-graphics", '{"choice":"lowest"}'); } catch { /* not a page of the site */ } };
  /** Opens a page in a browser that has been nowhere yet, and keeps what goes wrong. */
  const visit = async (path, title, act, { before = () => {} } = {}) => {
    const context = await browser.newContext({ ...options, colorScheme: "dark", serviceWorkers: "block" }), page = await context.newPage(), wrong = [], from = Date.now();
    page.on("console", (m) => m.type() === "error" && !/fonts\.g/.test(m.location().url) && wrong.push(`console: ${m.text()}`));
    page.on("pageerror", (e) => wrong.push(`error: ${e.message}`));
    page.on("response", (r) => r.status() >= 400 && !/fonts\.g/.test(r.url()) && wrong.push(`${r.status()} ${r.url()}`));
    page.on("requestfailed", (r) => !/fonts\.g/.test(r.url()) && !/abort|cancel/i.test(r.failure()?.errorText ?? "") && wrong.push(`${r.failure()?.errorText} ${r.url()}`)); // a film that is no longer wanted is broken off
    try {
      if (engine === "chromium") await page.addInitScript(lowest);
      await page.addInitScript(before);
      await page.goto(base + path, { waitUntil: "load" });
      await act(page);
      const { wide, seen } = await page.evaluate(() => ({ wide: document.documentElement.scrollWidth, seen: document.documentElement.clientWidth }));
      assert.ok(wide <= seen + 1, `the page is ${wide} wide on a screen of ${seen}`);
    } catch (e) { wrong.push(e.message); }
    await page.evaluate(() => scrollTo(0, 0)).catch(() => {});
    // Chromium has no picture to give of a page that it has not drawn yet, and a page of words is through its checks before that.
    for (let i = 0, no; ; i++) {
      await page.evaluate(() => new Promise((done) => requestAnimationFrame(() => requestAnimationFrame(done)))).catch(() => {});
      no = await page.screenshot({ path: join(shots, `${title}-${screen}.png`) }).then(() => null, (e) => e);
      if (no && i < 4) { await wait(250); continue; }
      if (no) wrong.push(`no picture of the page: ${no.message}`);
      break;
    }
    say(`${wrong.length ? "✗" : "✓"} ${title}, ${((Date.now() - from) / 1000).toFixed(1)} s${wrong.map((w) => `\n      ${w}`).join("")}`);
    trouble.push(...wrong);
    await context.close();
  };
  const stage = (page) => page.locator(".demo .stage canvas").first();
  const drawn = async (page) => {
    await stage(page).waitFor();
    let n = 0;
    await until(async () => (n = await colours(page, await stage(page).screenshot())) > 12, () => `the picture has ${n} colours`, 45000);
    return n;
  };
  /** No words of a lab may lie over others, in its panel, on its buttons or in the bar. What a box that scrolls leaves out is not there, and formulas are set as they need to be. */
  const clear = async (page, where = "") => {
    const over = await page.evaluate(() => {
      const all = [], walk = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
      for (let node; (node = walk.nextNode());) {
        const it = node.parentElement;
        if (!node.data.trim() || !it.closest(".demo, .labbar") || it.closest("math, .tex, option, script, style, svg, .skip") || !it.checkVisibility({ opacityProperty: true, visibilityProperty: true })) continue;
        const range = document.createRange();
        range.selectNodeContents(node);
        for (const r of range.getClientRects()) {
          let [l, t, x, y] = [r.left, r.top, r.right, r.bottom];
          const mid = (y - t) * 0.22; // a line is higher than its letters
          [t, y] = [t + mid, y - mid];
          for (let e = it; e && e !== document.body; e = e.parentElement) {
            const { overflowX, overflowY } = getComputedStyle(e);
            if (overflowX === "visible" && overflowY === "visible") continue;
            const b = e.getBoundingClientRect();
            [l, t, x, y] = [Math.max(l, b.left), Math.max(t, b.top), Math.min(x, b.right), Math.min(y, b.bottom)];
          }
          if (x - l <= 2 || y - t <= 2) continue;
          // What has passed under the picture or under a sheet, which can't be seen through, is not there either.
          const stack = document.elementsFromPoint((l + x) / 2, (t + y) / 2), at = stack.findIndex((e) => e === it || e.contains(it));
          if (stack.slice(0, Math.max(at, 0)).some((e) => !it.contains(e) && !/^rgba\(.*, 0(\.[0-4]\d*)?\)$|^transparent$/.test(getComputedStyle(e).backgroundColor))) continue;
          all.push({ words: node.data.trim().slice(0, 40), node, l, t, x, y });
        }
      }
      const out = new Set();
      all.forEach((a, i) => all.slice(i + 1).forEach((b) => {
        if (a.node !== b.node && Math.min(a.x, b.x) - Math.max(a.l, b.l) > 3 && Math.min(a.y, b.y) - Math.max(a.t, b.t) > 3) out.add(`"${a.words}" and "${b.words}"`);
      }));
      return [...out].slice(0, 5);
    });
    assert.deepEqual(over, [], `${where}words lie over each other: ${over.join("; ")}`);
  };
  /** The settings of a tab show whole, or in a strip that scrolls and has room for two of them or more. In these labs, always whole. */
  const WHOLE = new Set(["quantum-measurement", "spdc"]);
  const whole = async (page, name, tab) => {
    const { seen, all } = await page.locator(".group:not([hidden])").evaluate((it) => ({ seen: it.clientHeight, all: it.scrollHeight }));
    if (all > seen + 1) console.log(`  ${name}, ${tab}: ${seen} of ${all} pixels of its settings show, and the rest scrolls`);
    assert.ok(all <= seen + 1 || (seen >= 150 && !WHOLE.has(name)), `${tab}: only ${seen} of ${all} pixels of its settings show`);
  };
  const button = (page, name) => page.getByRole("button", { name, exact: true }).first();
  /** The Tab key comes to all that a hand can press. WebKit leaves out links and buttons unless somebody asks for them in its settings, so this is for Chromium. */
  const reached = async (page) => {
    if (engine !== "chromium") return;
    if (await button(page, "Pause").isVisible()) await button(page, "Pause").click(); // a lab that plays leaves a computer without a graphics card little time for keys
    const left = await reach(page);
    assert.deepEqual(left, [], `the Tab key never comes to ${left.join(", ")}`);
  };

  await visit("", "front", async (page) => {
    await page.locator("#labs").waitFor();
    assert.ok(await page.locator("#labs .card").count() >= demos.length);
    await reached(page);
  });
  if (process.env.SWSLOW) { await lasts(engine, browser, options, { lowest, drawn, say: (it) => say(it.split("\n").map((x) => x.slice(0, 300)).join("\n")) }); return browser.close(); }
  if (engine !== "chromium") return browser.close();
  {
    const runs = +(process.env.RUNS ?? 1), par = +(process.env.PAR ?? 1);
    let next = 0, bad = 0, longest = 0;
    await Promise.all(Array.from({ length: par }, async () => { while (next < runs) { const n = ++next, t = Date.now(); const wrong = await moved(browser, { n, lowest, drawn, say: (line) => say(line.split("\n").map((it) => it.slice(0, 260)).join("\n")) }); longest = Math.max(longest, Date.now() - t); if (wrong.length) bad++; } }));
    console.log(`RESULT ${process.env.TRIAL}: ${runs - bad} of ${runs} passed, longest ${(longest / 1000).toFixed(1)} s`);
    await browser.close();
    return;
  }
  for (const name of names) {
    await visit(LAB(name), name, async (page) => {
      await drawn(page);
      await reached(page);
      for (const tab of [null, ...await page.locator(".groups button").all()]) {
        await tab?.click();
        await clear(page, tab ? `${await tab.innerText()}: ` : "");
        if (tab) await whole(page, name, await tab.innerText());
      }
    });
    await visit(`${LAB(name)}explained/`, `${name}-explained`, async (page) => {
      assert.ok(await page.getByRole("heading", { name: "What it leaves out, and where it stops" }).isVisible());
      assert.ok(await page.locator(".labbar .look").isVisible(), "the bar is there");
    });
  }

  // What the page does for hands: a hint until one has done something, a way back to how the lab opens, and the way to what explains it.
  await visit(LAB(HAND), "hint", async (page) => {
    await drawn(page);
    const hint = page.locator(".qmkit-way"), back = button(page, "Start over");
    await hint.waitFor();
    const [over, under] = [await hint.boundingBox(), await page.locator(".qmkit-buttons").last().boundingBox()];
    assert.ok(over.y + over.height <= under.y + 1, `the hint stands over the buttons: ${JSON.stringify([over, under])}`);
    assert.equal(await back.isVisible(), false);
    await page.screenshot({ path: join(shots, `hint-before-${screen}.png`) });
    const box = await stage(page).boundingBox(), [x, y] = [box.x + 0.5 * box.width, box.y + 0.45 * box.height];
    await page.mouse.move(x, y);
    await page.mouse.down();
    for (let i = 1; i <= 8; i++) await page.mouse.move(x + 12 * i, y);
    await page.mouse.up();
    await hint.waitFor({ state: "detached" });
    await until(() => back.isVisible(), "Start over comes once the picture is turned");
    await back.click();
    await until(async () => !(await back.isVisible()), "and goes once it is done");
    await page.reload({ waitUntil: "load" });
    await drawn(page);
    assert.equal(await hint.count(), 0, "a hand that knows the lab is not told again");
  });
  // A lab with guided walkthroughs: each is gone through to its end, and its words can be read at every step.
  for (const k of [1, 2, 3, 4]) await visit(LAB("quantum-measurement"), `walkthrough-${k}`, async (page) => {
    await drawn(page);
    if (engine === "chromium" && k === 1) { // the keys, before anything has been clicked
      await button(page, "Pause").waitFor();
      await page.keyboard.press("p");
      await button(page, "Play").waitFor();
      await page.keyboard.press("p");
      await page.keyboard.press("Space");
      await page.locator(".numbers", { hasText: /1 of \d+/ }).waitFor();
      await page.keyboard.press("r");
      await page.locator(".numbers", { hasText: /0 of \d+/ }).waitFor();
      await button(page, "Pause").waitFor();
    }
    const box = page.locator(".qm-now"), list = page.locator("select.qm-walks");
    const wide = await list.evaluate((it) => it.clientWidth / it.closest(".controls").clientWidth);
    assert.ok(wide > 0.9, `the list of walkthroughs is as wide as the panel: ${wide}`);
    await list.selectOption({ index: k });
    for (let i = 1; ; i++) {
      await until(async () => !(await box.locator(".qm-row button").nth(1).isDisabled()), "the step is there");
      await clear(page, `step ${i}: `);
      const [it, says] = [box.locator(".qm-row button").nth(1), await box.locator(".qm-step").innerText()];
      const [line, title] = [await box.locator(".qm-step").boundingBox(), await box.locator("h3").boundingBox()];
      assert.ok(line.y + line.height <= title.y + 1, `${says}: the title stands under the line over it`);
      // The button that goes on is in the window, with the setting that the step points at, and nothing of the tab's settings is cut off.
      const high = page.viewportSize().height;
      for (const e of [it, ...await page.locator(".qm-at").all()]) {
        const at = await e.boundingBox();
        assert.ok(at.y >= 0 && at.y + at.height <= high + 1, `${says}: ${await e.innerText()} is at ${Math.round(at.y)} to ${Math.round(at.y + at.height)} in a window of ${high}`);
      }
      const [seen, all] = await page.locator(".group:not([hidden])").evaluate((g) => [g.clientHeight, g.scrollHeight]);
      assert.ok(all <= seen + 1, `${says}: ${seen} of ${all} pixels of the tab's settings show`);
      if (i === 1 || i === 4) await page.screenshot({ path: join(shots, `walkthrough-${k}-${i}-${screen}.png`) });
      const does = await it.innerText();
      await it.click();
      if (does === "Finish") break;
      assert.ok(i < 40, "it comes to an end");
    }
    assert.equal(await box.locator(".qm-step").isVisible(), false);
  });
  // No full screen, as on an iPhone: the picture fills the window, and the buttons over it go and come.
  await visit(LAB(PLAYS), "filled", async (page) => {
    await drawn(page);
    const fills = () => page.evaluate(() => {
      const { left, top, width, height } = document.querySelector(".demo .stage").getBoundingClientRect(), bar = document.querySelector(".labbar");
      return { stage: [left, top, width, height].map(Math.round), window: [0, 0, innerWidth, innerHeight], foot: document.querySelector("footer.kits").offsetHeight, bar: Math.round(bar.getBoundingClientRect().width), seen: getComputedStyle(bar).opacity };
    });
    await page.locator(".labbar .full").click();
    await wait(600);
    let now = await fills();
    assert.ok(now.stage.every((v, i) => Math.abs(v - now.window[i]) <= 1), `the picture fills the window: ${JSON.stringify(now)}`);
    assert.ok(now.foot === 0 && now.bar < 160 && now.seen === "1", JSON.stringify(now));
    await page.screenshot({ path: join(shots, `filled-now-${screen}.png`) });
    await until(async () => (await fills()).seen === "0", "the buttons go after three seconds", 8000);
    await page.mouse.move(40, 200);
    await page.mouse.move(60, 220);
    await until(async () => (await fills()).seen === "1", "and come back", 3000);
    await page.locator(".labbar .side").click();
    await wait(300);
    now = await fills();
    assert.ok(now.foot > 0 && await page.locator(".demo .beside").isVisible(), "the settings are back, and the page with them");
  }, { before: () => Object.defineProperty(Document.prototype, "fullscreenEnabled", { get: () => false }) });
  // The menu behind the circle: less motion, and the lab rests.
  await visit(LAB(PLAYS), "menu", async (page) => {
    await drawn(page);
    await until(() => button(page, "Pause").isVisible(), "it plays by itself");
    await page.locator(".labbar .look").click();
    await page.locator('.view [data-row="motion"] label', { hasText: "Less" }).click();
    await until(() => button(page, "Play").isVisible(), "less motion, and it rests");
    await page.locator('.view [data-row="colours"] label', { hasText: "Light" }).click();
    await until(() => page.evaluate(() => getComputedStyle(document.body).backgroundColor === "rgb(255, 255, 255)"), "light colours");
  });
  // Another system of units, where the picture keeps its own and says so.
  await visit(`embed/${KEEPS}/?units=si`, "units", async (page) => {
    await page.locator("canvas").first().waitFor();
    const tag = page.locator(".qmkit-units");
    await until(() => tag.isVisible(), "the picture says that it keeps its own units");
    assert.match(await tag.innerText(), /natural units/);
  });
  if (engine === "chromium") await moved(browser, { lowest, drawn, say });
  await lasts(engine, browser, options, { lowest, drawn, say });
  await browser.close();
}));
server.close();
if (trouble.length) {
  console.error(`${trouble.length} things are wrong`);
  process.exitCode = 1;
}
