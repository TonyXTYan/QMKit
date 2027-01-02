// A lab opens in a frame while the site's worker changes: does it load? The harness page does everything itself and tells the server, so it needs no devtools.
import { createServer } from "node:http";
import { createHash } from "node:crypto";
import { existsSync, readFileSync, statSync, mkdtempSync } from "node:fs";
import { spawn } from "node:child_process";
import { createRequire } from "node:module";
import { extname, join, resolve } from "node:path";
import { tmpdir } from "node:os";
const [site] = process.argv.slice(2), E = process.env, AT = "/QMKit/", N = +(E.RUNS ?? 40), J = +(E.FILES ?? 30), MAX = +(E.LATE ?? 400);
const playwright = createRequire(join(resolve(E.PLAYWRIGHT_AT), "x.js"))("playwright");
const TYPES = { ".html": "text/html", ".js": "text/javascript", ".json": "application/json", ".css": "text/css", ".svg": "image/svg+xml", ".wasm": "application/wasm", ".webp": "image/webp", ".mp4": "video/mp4", ".woff2": "font/woff2" };
const wait = (ms) => new Promise((done) => setTimeout(done, ms));
let gen = 0, late = 0, log = [], t0 = 0, finish;
const over = new Promise((done) => (finish = done)), runs = [];
const page = `<!doctype html><title>race</title><script type="module">
const wait = (ms) => new Promise((done) => setTimeout(done, ms)), say = (it) => fetch("/say", { method: "POST", body: JSON.stringify(it) }).then((r) => r.text());
const N = ${N}, CHANGE = ${E.CHANGE !== "0"};
for (let i = 1; i <= N; i++) {
  for (const it of await navigator.serviceWorker.getRegistrations()) await it.unregister();
  for (const it of await caches.keys()) await caches.delete(it);
  await say({ gen: 2 * i, late: 0 });
  const reg = await navigator.serviceWorker.register("${AT}sw.js", { scope: "${AT}", updateViaCache: "none" });
  const first = reg.installing ?? reg.waiting ?? reg.active;
  while (first.state !== "activated") await wait(10);
  if (${E.KEEP === "1"}) await new Promise((done) => { const c = new MessageChannel(); c.port1.onmessage = ({ data }) => data.pages && done(); first.postMessage({ keep: [location.origin + "${AT}lab/bloch/"], marks: [] }, [c.port2]); setTimeout(done, 15000); });
  const late = Math.round(Math.random() * ${MAX});
  if (CHANGE) await say({ gen: 2 * i + 1, late });
  const frame = document.createElement("iframe");
  frame.style = "width:1200px;height:800px";
  const t = performance.now();
  let took = null, changed = null;
  first.addEventListener("statechange", () => { if (first.state === "redundant") changed ??= Math.round(performance.now() - t); });
  const loaded = new Promise((done) => frame.addEventListener("load", () => { took = Math.round(performance.now() - t); done(); }));
  frame.src = "${AT}lab/bloch/?n=" + i;
  document.body.append(frame);
  if (CHANGE) reg.update().catch(() => {});
  await Promise.race([loaded, wait(12000)]);
  let seen = "";
  try { const d = frame.contentDocument, its = frame.contentWindow.performance.getEntriesByType("resource"); seen = { state: d.readyState, canvas: !!d.querySelector(".demo canvas"), came: its.length, by: frame.contentWindow.navigator.serviceWorker.controller?.state }; } catch (e) { seen = String(e); }
  if (${!!E.GENTLE} && took !== null) { // what offline.js would do once the page is there
    await wait(300);
    const next = reg.installing ?? reg.waiting;
    for (let n = 0; next && next.state === "installing" && n < 500; n++) await wait(10);
    next?.postMessage({ take: 1 });
    for (let n = 0; next && next.state !== "activated" && n < 500; n++) await wait(10);
    seen.next = next?.state;
  }
  let later = null;
  if (took === null) { await wait(${+(E.LONGER ?? 0)}); later = took; }
  await say({ run: i, late, took, changed, seen, later, log: took === null });
  frame.remove();
}
await say({ over: 1 });
</script><body>`;
const server = createServer(async (ask, answer) => {
  const url = new URL(ask.url, "http://x"), path = decodeURIComponent(url.pathname);
  if (path === "/race.html") return answer.writeHead(200, { "content-type": "text/html" }).end(page);
  if (path === "/say") {
    let text = ""; for await (const it of ask) text += it;
    const it = JSON.parse(text); answer.end("ok");
    if (it.gen) { gen = it.gen; late = it.late; log = []; t0 = Date.now(); return; }
    if (it.over) return finish();
    runs.push(it);
    console.log(`  ${it.took === null ? "HANGS" : "loads"} run ${it.run}: new worker's file ${it.late} ms late, old one gone at ${it.changed}, loaded at ${it.took}, ${JSON.stringify(it.seen)}${it.took === null ? ` later ${it.later}` : ""}`);
    if (it.took > 3000) console.log("      SLOW");
    if (it.log) { const files = log.filter((l) => !/fetch event/.test(l)); console.log(`      asked of the server: ${files.length}: ${files.slice(0, 8).join(" | ")}`); const ev = log.filter((l) => /fetch event/.test(l)); if (ev.length) console.log(`      events: ${ev.length}: ${ev.slice(0, 12).join(" | ")}`); }
    return;
  }
  if (path.startsWith("/seen/")) { log.push(`${Date.now() - t0} fetch event ${path.slice(6)}`); return answer.end("ok"); }
  log.push(`${Date.now() - t0} ${path.replace(AT, "")}`);
  let file = path.startsWith(AT) && !path.includes("..") ? join(site, path.slice(AT.length)) : "";
  if (file && existsSync(file) && statSync(file).isDirectory()) file = join(file, "index.html");
  if (!file || !existsSync(file)) return answer.writeHead(404).end();
  let all = readFileSync(file);
  if (path === `${AT}sw.js`) { await wait(late); all = all.toString(); if (E.GENTLE) { const was = 'self.addEventListener("install", () => self.skipWaiting());'; if (!all.includes(was)) throw new Error("no skipWaiting"); all = all.replace(was, 'self.addEventListener("message", ({ data }) => { if (data?.take) self.skipWaiting(); });'); } all = `${all}\n// ${gen}\n${E.EVENTS ? `self.addEventListener("fetch", (e) => { fetch("/seen/${gen}/" + e.request.url.split("/").pop().split("?")[0]); });` : ""}`; }
  else if (/\.(js|css)$/.test(file)) await wait(J);
  else if (gen % 2 && path === `${AT}lab/bloch/`) await wait(+(E.PAGE ?? 0));
  if (/\.(html|js|css|json)$/.test(file) && path !== `${AT}sw.js`) { // every iteration and every build has marks of its own
    const turn = (m) => createHash("md5").update(m + gen).digest("hex").slice(0, 10);
    all = all.toString().replace(/([?&]v=)([0-9a-f]{10})\b/g, (_, v, m) => v + turn(m));
    if (path.endsWith("files.json")) { const { marks, files } = JSON.parse(all); all = JSON.stringify({ marks: marks.map(turn), files: Object.fromEntries(Object.entries(files).map(([name, it]) => { const [sum, ...inner] = it.split(" "); return [name, [sum, ...inner.map(turn)].join(" ")]; })) }); }
  }
  answer.writeHead(200, { "content-type": TYPES[extname(file)] ?? "application/octet-stream", "cache-control": "max-age=0" }).end(all);
});
await new Promise((done) => server.listen(0, "127.0.0.1", done));
const at = `http://127.0.0.1:${server.address().port}/race.html`;
let stop;
if (E.ENGINE === "bare") {
  const it = spawn(playwright.chromium.executablePath(), ["--headless=new", "--no-sandbox", "--disable-gpu", "--no-first-run", `--user-data-dir=${mkdtempSync(join(tmpdir(), "bare-"))}`, at], { stdio: "ignore" });
  stop = () => it.kill();
} else {
  const browser = await playwright[E.ENGINE].launch(), page = await browser.newPage();
  page.on("pageerror", (e) => console.log(`  error ${e.message}`));
  await page.goto(at);
  stop = () => browser.close();
}
await Promise.race([over, wait(14 * 60e3)]);
await stop();
server.close();
const times = runs.map((it) => it.took ?? 12000).sort((a, b) => a - b);
console.log(`  load times: median ${times[times.length >> 1]}, longest five ${times.slice(-5).join(", ")} ms`);
const mid = runs.filter((it) => it.changed !== null);
if (E.GENTLE) console.log(`  took over after the page had loaded: ${runs.filter((it) => it.seen.next === "activated").length}`);
console.log(`RESULT ${E.TRIAL}: over 3 s ${runs.filter((it) => (it.took ?? 12000) > 3000).length}, ${runs.filter((it) => it.took === null).length} of ${runs.length} hang, the worker changed in time in ${mid.length}`);
process.exit(0);
