// Real pages of the built sites, each in a window of its own, while the site's worker changes: does every lab open, and does the button of the front page work?
//     SITES=OLD,NEW FROM=0|1 TO=0|1 MODE=lab|claim|button node tests/race.mjs     FROM is the site before the change, TO the one that comes
// The harness page is outside the site's folder, so it is no page of the site to the worker. It tells the server all, so Chromium needs no devtools here.
import { createServer } from "node:http";
import { createHash } from "node:crypto";
import { existsSync, readFileSync, statSync, mkdtempSync } from "node:fs";
import { spawn } from "node:child_process";
import { createRequire } from "node:module";
import { extname, join, resolve } from "node:path";
import { tmpdir } from "node:os";
const E = process.env, AT = "/QMKit/", N = +(E.RUNS ?? 40), FILES = +(E.FILES ?? 40), PAGE = +(E.PAGE ?? 400), LATE = +(E.LATE ?? 60), MODE = E.MODE ?? "lab", sites = E.SITES.split(",");
const playwright = createRequire(join(resolve(E.PLAYWRIGHT_AT), "x.js"))("playwright");
const TYPES = { ".html": "text/html", ".js": "text/javascript", ".json": "application/json", ".css": "text/css", ".svg": "image/svg+xml", ".wasm": "application/wasm", ".webp": "image/webp", ".mp4": "video/mp4", ".woff2": "font/woff2" };
const wait = (ms) => new Promise((done) => setTimeout(done, ms));
let gen = 0, late = 0, finish;
const signal = () => { let go; const it = new Promise((done) => (go = done)); it.go = go; return it; };
let hold = false, asked = signal(), shown = signal(); // the new worker is asked for, and the lab's page
const over = new Promise((done) => (finish = done)), runs = [];
const page = `<!doctype html><title>race</title><script type="module">
const AT = "${AT}", MODE = "${MODE}", TWO = ${!!E.TWO}, GIVE_UP = 45000;
const wait = (ms) => new Promise((done) => setTimeout(done, ms)), say = (it) => fetch("/say", { method: "POST", body: JSON.stringify(it) }).then((r) => r.text());
const until = async (is, ms) => { for (const t = Date.now(); Date.now() - t < ms; await wait(20)) { let it; try { it = await is(); } catch {} if (it) return it; } return null; };
const loaded = new Map();
new BroadcastChannel("race").onmessage = ({ data }) => loaded.set(data.at, data.when);
const HOW = "${E.HOW ?? "window"}"; // the lab opens in a new window, by a link in one that has a page of the site already, or in a frame
/** Opens a page in a window of its own, in the window that is given, or in a frame of this page. */
const show = (path, within) => {
  const it = { t: Date.now(), at: AT + path, w: within === "frame" ? null : within ?? open(AT + path, "_blank", "width=1200,height=800") };
  if (within === "frame") { const f = document.createElement("iframe"); f.style = "width:1200px;height:800px"; f.src = it.at; document.body.append(f); it.w = { get closed() { return !f.isConnected; }, close: () => f.remove() }; }
  else if (within) within.location.href = it.at;
   it.took = async () => { const when = await until(() => loaded.get(it.at), GIVE_UP); return when && when - it.t; }; return it; };
const closed = async (it) => { it.w.close(); await until(() => it.w.closed, 2000); };
const clear = async () => {
  for (const it of await navigator.serviceWorker.getRegistrations()) await it.unregister();
  await until(async () => !(await navigator.serviceWorker.getRegistrations()).length, 5000);
  for (const it of await caches.keys()) await caches.delete(it);
};
const register = () => navigator.serviceWorker.register(AT + "sw.js", { scope: AT, updateViaCache: "none" });
const states = (reg) => [reg.installing, reg.waiting, reg.active].map((it) => it?.state ?? "none").join(", ");
async function lab(i) {
  await say({ gen: 2 * i, late: 0 });
  const reg = await register(), first = reg.installing ?? reg.waiting ?? reg.active;
  await until(() => first.state === "activated", 20000);
  await new Promise((done) => { const c = new MessageChannel(); c.port1.onmessage = ({ data }) => data.pages && done(); first.postMessage({ keep: [location.origin + AT + "lab/bloch/"], marks: [] }, [c.port2]); setTimeout(done, 15000); });
  const other = TWO || HOW === "link" ? show("lab/bloch/?first=" + i) : null;
  if (other) await other.took();
  const late = Math.round(Math.random() * ${LATE});
  await say({ gen: 2 * i + 1, late, hold: true });
  let gone = null;
  first.addEventListener("statechange", () => { if (first.state === "redundant") gone ??= Date.now(); });
  let refused = null;
  reg.update().catch((e) => { refused = String(e); });
  const inTime = await say({ asked: true }); // the browser has asked for the new worker, and gets it only once the lab opens
  const it = show("lab/bloch/?n=" + i, HOW === "link" ? other.w : HOW === "frame" ? "frame" : undefined);
  const took = await it.took(), under = gone !== null && (took === null || gone < it.t + took);
  await until(() => !reg.installing, 10000);
  await wait(Math.random() * 300);
  const open = { workers: states(reg), same: first.state === "activated" };
  if (other && HOW !== "link") { await closed(other); await wait(500); open.oneLeft = first.state === "activated"; }
  await closed(it);
  if (Math.random() < 0.7) await wait(Math.random() * 120);
  const back = show("lab/bloch/?back=" + i), again = await back.took();
  await wait(200);
  const atBack = first.state;
  await closed(back);
  const t = Date.now(), swapped = await until(() => first.state === "redundant" && reg.active?.state === "activated" && !reg.waiting, 15000);
  return { took, under, late, goneAt: gone && gone - it.t, inTime, refused, open, again, atBack, swapped: swapped ? Date.now() - t : null };
}
async function claim(i) { // the first visit of all: the site's first worker comes while another tab is loading
  await say({ gen: 2 * i + 1, late: 0 });
  const it = show("lab/bloch/?n=" + i);
  const at = Math.round(Math.random() * 400);
  await wait(at);
  const reg = await register();
  const took = await it.took();
  await until(() => reg.active?.state === "activated", 10000);
  await closed(it);
  return { took, at };
}
async function button(i) {
  await say({ gen: 2 * i, late: 0 });
  const it = show("?n=" + i), d = () => it.w.document, press = () => d().querySelector(".kits .keep"), words = () => d().querySelector(".kits .kept").textContent;
  await it.took();
  const ready = await until(() => !press().hidden && words(), 30000);
  const reg = await navigator.serviceWorker.getRegistration(AT), first = reg.active;
  await say({ gen: 2 * i + 1, late: 0 });
  await reg.update();
  await until(() => !reg.installing && (reg.waiting?.state === "installed" || reg.active !== first), 20000);
  await wait(1500);
  const workers = states(reg), same = reg.active === first, before = words();
  press().click();
  const t = Date.now(), done = await until(() => !press().disabled && words() !== before, 90000);
  const its = { took: done ? Date.now() - t : null, under: !same, workers, grey: press().disabled, words: words(), ready: !!ready };
  await closed(it);
  return its;
}
for (let i = 1; i <= ${N}; i++) { await clear(); let it; try { it = await { lab, claim, button }[MODE](i); } catch (e) { it = { error: String(e.stack) }; } await say({ run: i, ...it }); }
await say({ over: 1 });
</script><body>`;
const TELL = '<script>addEventListener("load", () => new BroadcastChannel("race").postMessage({ at: location.pathname + location.search, when: Date.now() }));</script>';
const server = createServer(async (ask, answer) => {
  const path = decodeURIComponent(new URL(ask.url, "http://x").pathname);
  if (path === "/race.html") return answer.writeHead(200, { "content-type": "text/html" }).end(page);
  if (path === "/say") {
    let text = ""; for await (const it of ask) text += it;
    const it = JSON.parse(text);
    if (it.asked) return answer.end(await Promise.race([asked.then(() => "yes"), wait(3000).then(() => "no")]));
    if (it.gen) { gen = it.gen; late = it.late; hold = !!it.hold; asked = signal(); shown = signal(); return answer.end("ok"); }
    answer.end("ok");
    if (it.over) return finish();
    runs.push(it);
    console.log(`  ${JSON.stringify(it)}`);
    return;
  }
  const site = sites[+(gen % 2 ? E.TO : E.FROM)];
  let file = path.startsWith(AT) && !path.includes("..") ? join(site, path.slice(AT.length)) : "";
  if (file && existsSync(file) && statSync(file).isDirectory()) file = join(file, "index.html");
  if (!file || !existsSync(file)) return answer.writeHead(404).end();
  let all = readFileSync(file);
  if (path === `${AT}sw.js`) { all = `${all}\n// ${gen}\n`; asked.go(); if (hold) await Promise.race([shown, wait(5000)]); await wait(late); }
  else if (/\.(js|css)$/.test(file)) await wait(FILES);
  else if (gen % 2 && path === `${AT}lab/bloch/`) { shown.go(); await wait(PAGE); }
  if (/\.(html|js|css|json)$/.test(file) && path !== `${AT}sw.js`) { // every build has marks of its own
    const turn = (m) => createHash("md5").update(m + gen).digest("hex").slice(0, 10);
    all = all.toString().replace(/([?&]v=)([0-9a-f]{10})\b/g, (_, v, m) => v + turn(m));
    if (path.endsWith("files.json")) { const { marks, files } = JSON.parse(all); all = JSON.stringify({ marks: marks.map(turn), files: Object.fromEntries(Object.entries(files).map(([name, it]) => { const [sum, ...inner] = it.split(" "); return [name, [sum, ...inner.map(turn)].join(" ")]; })) }); }
    if (file.endsWith(".html")) all = all.replace(/<head>|<meta charset[^>]*>/i, (it) => it + TELL);
  }
  const head = { "content-type": TYPES[extname(file)] ?? "application/octet-stream", "cache-control": "max-age=0", "accept-ranges": "bytes" };
  const part = /^bytes=(\d+)-(\d*)$/.exec(ask.headers.range ?? "");
  if (!part) return answer.writeHead(200, head).end(all);
  const [a, b] = [+part[1], part[2] ? Math.min(+part[2], all.length - 1) : all.length - 1];
  answer.writeHead(206, { ...head, "content-range": `bytes ${a}-${b}/${all.length}`, "content-length": b - a + 1 }).end(all.subarray(a, b + 1));
});
await new Promise((done) => server.listen(0, "127.0.0.1", done));
const at = `http://127.0.0.1:${server.address().port}/race.html`;
let stop;
if (E.ENGINE === "bare") {
  const it = spawn(playwright.chromium.executablePath(), ["--headless=new", "--no-sandbox", "--disable-gpu", "--no-first-run", "--disable-popup-blocking", "--disable-background-timer-throttling", "--disable-renderer-backgrounding", "--disable-backgrounding-occluded-windows", `--user-data-dir=${mkdtempSync(join(tmpdir(), "bare-"))}`, at], { stdio: "ignore" });
  stop = () => it.kill();
} else {
  const browser = await playwright[E.ENGINE].launch(), page = await browser.newPage();
  page.on("pageerror", (e) => console.log(`  error ${e.message}`));
  await page.goto(at);
  stop = () => browser.close();
}
await Promise.race([over, wait(28 * 60e3)]);
await stop();
server.close();
const slow = (key) => runs.filter((it) => it[key] === null || it[key] > 3000).length, of = (is) => runs.filter((it) => { try { return is(it); } catch { return false; } }).length, mid = (key) => runs.map((it) => it[key] ?? 45000).sort((a, b) => a - b)[runs.length >> 1];
console.log(`RESULT ${E.TRIAL}: ${runs.length} runs, ${of((it) => it.error)} with an error. Worker changed under the page: ${of((it) => it.under)}. ${MODE === "button" ? "Button that never came back" : "Blank for over 3 s"}: ${MODE === "button" ? of((it) => it.took === null) : slow("took")} (never within 45 s: ${of((it) => it.took === null)}), median ${mid("took")} ms.`
  + (MODE === "lab" ? ` Closed and opened again: blank ${slow("again")}, median ${mid("again")} ms. Old one still at work while open: ${of((it) => it.open.same)}${E.TWO ? `, with one of two tabs closed: ${of((it) => it.open.oneLeft)}` : ""}. New one at work when opened again: ${of((it) => it.atBack === "redundant")}, in the end: ${of((it) => it.swapped !== null)}.` : ""));
process.exit(0);
