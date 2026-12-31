// The button "Test all labs on this device" at the bottom of a front page. It opens every lab of the list one after another, lets it play for a moment, and tells how
// many frames a second came. Automatic graphics learns meanwhile, as in any visit, so afterwards each lab starts at the level that this device can do.
// Nothing leaves the browser. The results can be saved as a file, a line of JSON for each lab.
//
// tools/devices.mjs in the branch labs-shared drives it on real devices, by its address:
//     ?speed                       starts by itself
//     &only=bell,tunnelling        these labs alone
//     &levels=all                  on every level that a lab has, and not only as it is set
//     &controls                    moves every slider of a lab to both ends, for the errors that come of it
//     &seconds=2                   how long each is watched
// `labSpeed` has what it found so far: { done, about, names, results }, `names` being those of all labs that it goes through.
{
  const { kit, lines } = document.currentScript.dataset;
  const LINES = JSON.parse(lines);
  const button = document.querySelector(".kits .speed");
  const asked = new URLSearchParams(location.search);
  const SECONDS = Math.min(Math.max(Number(asked.get("seconds")) || 2, 0.2), 60);
  const PATIENCE = 20000; // ms that a lab may take to open
  const WARM = 900; // ms at first that say nothing: shaders are compiled then
  const GOOD = 45; // frames a second, below which automatic makes a picture coarser
  const sleep = (ms) => new Promise((go) => setTimeout(go, ms));
  const make = (tag, more = {}, ...inside) => {
    const it = Object.assign(document.createElement(tag), more);
    it.append(...inside);
    return it;
  };
  const cards = () => [...document.querySelectorAll("#labs [data-name]")].map((card) => {
    const link = card.querySelector("a");
    return { name: card.dataset.name, title: card.querySelector("h3")?.textContent.trim() ?? card.dataset.name, href: link?.href.replace(/[?#].*$/, "") };
  }).filter(({ name, href }) => href && !/\/xr\//.test(href) && (!asked.get("only") || asked.get("only").split(",").includes(name)));

  /** The times between the frames of a window, in ms, over so many ms. A window that stands still gives what it had. */
  const frames = (win, ms) => new Promise((done) => {
    const times = [];
    let first = null, last = 0;
    const late = setTimeout(() => done(times), ms + 5000);
    const step = (t) => {
      if (first === null) first = t;
      else times.push(t - last);
      last = t;
      if (t - first < ms) return win.requestAnimationFrame(step);
      clearTimeout(late);
      done(times);
    };
    win.requestAnimationFrame(step);
  });
  const round = (v) => Math.round(v * 10) / 10;
  /** The middle one of them and the slowest twentieth. */
  const told = (times) => {
    const all = [...times].sort((a, b) => a - b), at = (share) => all[Math.min(Math.floor(share * all.length), all.length - 1)] ?? null;
    return all.length ? { fps: Math.round(1000 / at(0.5)), middle: round(at(0.5)), slow: round(at(0.95)), longest: round(at(1)), frames: all.length } : { fps: 0, frames: 0 };
  };
  const card = () => {
    try {
      const gl = document.createElement("canvas").getContext("webgl"), more = gl?.getExtension("WEBGL_debug_renderer_info");
      return gl ? String(gl.getParameter(more ? more.UNMASKED_RENDERER_WEBGL : gl.RENDERER)) : null;
    } catch { return null; }
  };

  /** Opens a lab in `stage` and gives what it found, a line for each level. */
  async function test({ name, title, href }, stage) {
    const errors = [], lines = [];
    const before = { ...sessionStorage }; // the settings of the labs in this tab, which a lab in a frame shares
    const frame = make("iframe", { title, src: href, tabIndex: -1 });
    let ready = null, page = null;
    const look = setInterval(() => {
      let doc = null;
      try { doc = frame.contentDocument; } catch { /* not a page of this site */ }
      if (!doc || doc === page || doc.URL === "about:blank") return;
      page = doc;
      const win = frame.contentWindow;
      win.addEventListener("lab-ready", ({ detail }) => (ready = detail ?? {}));
      win.addEventListener("error", (e) => errors.push(String(e.message ?? `${e.target?.src ?? e.target?.href} did not load`)), true);
      win.addEventListener("unhandledrejection", (e) => errors.push(String(e.reason?.message ?? e.reason)));
      const { error } = win.console;
      win.console.error = (...words) => (errors.push(words.map(String).join(" ")), error.apply(win.console, words));
    }, 4);
    stage.replaceChildren(frame);
    try {
      const began = performance.now(), failed = () => page?.querySelector(".failed:not([hidden])");
      const other = () => page?.readyState === "complete" && !page.querySelector(".labbar, #lab-bar"); // a page of the list that is no lab, such as a benchmark
      while (!ready && !failed() && !other() && performance.now() - began < PATIENCE) await sleep(20);
      if (!ready && other()) return [];
      const opened = Math.round(performance.now() - began), it = { lab: `${kit}/${name}`, title };
      if (!ready) return [{ ...it, opened: null, error: failed() ? "did not start" : `was not there after ${PATIENCE / 1000} s`, errors }];
      const win = frame.contentWindow, graphics = win.labGraphics, was = graphics?.get();
      const all = asked.get("levels") === "all" && graphics ? graphics.levels : [was ?? null];
      [...page.querySelectorAll(".demo button")].find((it) => it.textContent.trim() === "Play")?.click(); // one that waits, or has been asked for less motion
      for (const level of all) {
        if (all.length > 1) graphics.set(level);
        await sleep(WARM);
        while (document.visibilityState === "hidden") await sleep(200); // a page that is put away draws nothing
        const drawn = ready.drawn?.(), found = told(await frames(win, SECONDS * 1000));
        const canvas = [...page.querySelectorAll(".demo canvas")].sort((a, b) => b.width * b.height - a.width * a.height)[0];
        lines.push({ ...it, opened, asked: level, level: graphics?.now() ?? null, ...found, ...(drawn != null && { pictures: Math.round((ready.drawn() - drawn) / SECONDS) }), pixels: canvas ? [canvas.width, canvas.height] : null, how: ready.how?.() ?? null });
      }
      if (all.length > 1) graphics.set(was);
      if (asked.has("controls")) await shake(page);
      for (const line of lines) line.errors = errors;
      return lines;
    } finally {
      clearInterval(look);
      frame.remove();
      for (const key of Object.keys(sessionStorage)) if (!(key in before)) sessionStorage.removeItem(key);
      for (const [key, value] of Object.entries(before)) sessionStorage.setItem(key, value);
    }
  }
  async function shake(page) {
    for (const slider of page.querySelectorAll('.demo input[type="range"]')) {
      if (slider.disabled || !slider.isConnected) continue;
      const was = slider.value;
      for (const value of [slider.min, slider.max, was]) {
        slider.value = value;
        slider.dispatchEvent(new slider.ownerDocument.defaultView.Event("input", { bubbles: true }));
        await sleep(60);
      }
    }
  }

  const words = ({ error, fps, slow }) => (error ? ["", error] : [String(fps), `${slow} ms`]);
  function table(results) {
    const rows = [...results].sort((a, b) => (a.fps ?? -1) - (b.fps ?? -1)).map((it) => {
      const [fps, slow] = words(it);
      return make("tr", { className: it.error || it.errors.length || it.fps < GOOD ? "low" : "" }, make("td", { textContent: it.title }), make("td", { textContent: fps }), make("td", { textContent: slow }), make("td", { textContent: it.level ?? "" }));
    });
    const head = make("tr", {}, ...["Lab", "Frames a second", "Slowest twentieth", "Graphics"].map((it) => make("th", { textContent: it, scope: "col" })));
    return make("table", {}, make("thead", {}, head), make("tbody", {}, ...rows));
  }
  const save = ({ about, results }) => {
    const text = [about, ...results].map((it) => JSON.stringify(it)).join("\n");
    const link = make("a", { href: URL.createObjectURL(new Blob([`${text}\n`], { type: "application/jsonl" })), download: `${kit}-speed.jsonl` });
    link.click();
    setTimeout(() => URL.revokeObjectURL(link.href), 1000);
  };

  async function run() {
    const all = cards(), results = [];
    let stopped = false, joke = 0, wake = null;
    const state = globalThis.labSpeed = { done: false, about: null, names: all.map(({ name }) => name), results };
    const [title, line, stage] = [make("h2", { id: "speed-title" }), make("p", { className: "fun", ariaHidden: "true" }), make("div", { className: "stage" })];
    const bar = make("progress", { max: all.length, value: 0 });
    const stop = make("button", { type: "button", textContent: "Stop" });
    const top = make("div", { className: "row" }, title, stop);
    const box = make("dialog", { className: "speedtest" }, top, bar, line, stage);
    box.setAttribute("aria-labelledby", title.id);
    bar.setAttribute("aria-label", "Labs tested");
    stop.addEventListener("click", () => box.close());
    box.addEventListener("close", () => { stopped = true; box.remove(); clearInterval(joke); wake?.release().catch(() => {}); for (const it of still) it.play().catch(() => {}); });
    const still = [...document.querySelectorAll("video")].filter((it) => !it.paused);
    for (const it of still) it.pause(); // the pictures of the list behind this would take their share
    let k = Math.floor(Math.random() * LINES.length);
    const fun = () => (line.textContent = `${LINES[k++ % LINES.length]}…`);
    joke = matchMedia("(prefers-reduced-motion: reduce)").matches ? 0 : setInterval(fun, 2200);
    fun();
    document.body.append(box);
    title.textContent = "Measuring this screen";
    box.showModal();
    navigator.wakeLock?.request("screen").then((it) => (stopped ? it.release() : (wake = it)), () => {}); // or a phone would go dark meanwhile
    const rate = told(await frames(window, 1000)).fps;
    state.about = { kit, when: new Date().toISOString(), browser: navigator.userAgent, window: [innerWidth, innerHeight], pixelRatio: devicePixelRatio, rate, processors: navigator.hardwareConcurrency ?? null, card: card(), seconds: SECONDS };
    for (const [i, it] of all.entries()) {
      if (stopped) return;
      title.textContent = `${i + 1} of ${all.length}: ${it.title}`;
      bar.value = i;
      results.push(...await test(it, stage).catch((e) => [{ lab: `${kit}/${it.name}`, title: it.title, error: String(e?.message ?? e), errors: [] }]));
    }
    if (stopped) return;
    state.done = true;
    clearInterval(joke);
    const good = results.filter(({ fps }) => fps >= GOOD).length;
    title.textContent = `${good} of ${results.length} ran at ${GOOD} frames a second or more`;
    const kept = make("button", { type: "button", textContent: "Save the results" });
    kept.addEventListener("click", () => save(state));
    stop.textContent = "Close";
    line.className = "note";
    line.ariaHidden = null;
    line.textContent = `This screen shows ${rate} a second. Where graphics is on automatic, each lab now starts at the level that it found here.`;
    top.insertBefore(kept, stop);
    bar.remove();
    stage.remove();
    box.append(table(results));
    stop.focus();
  }
  if (button && cards().length) {
    button.hidden = false;
    button.addEventListener("click", run);
    if (asked.has("speed")) run();
  }
}
