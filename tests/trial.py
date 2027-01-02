import sys
s = open("tests/trial-base-%s.mjs" % ("3" if sys.argv[1] == "last" else "1")).read()
def sub(a, b):
    global s
    assert s.count(a) == 1, (s.count(a), a)
    s = s.replace(a, b)
sub("createServer((ask, answer) => {\n    const it = as(", "createServer(async (ask, answer) => {\n    const it = as(")
sub("    const { path, whole, change } = it;\n", "    const { path, whole, change } = it;\n    if (it.slow) await wait(it.slow);\n    if (it.none) return answer.writeHead(404).end();\n")
site = '''    if (time === "since") {
      const E = process.env, slow = /lab\\/thumbs\\/.*webp$/.test(path) ? +(E.SLOW ?? 0) : 0;
      if (path === `${AT}sw.js`) return { path, change: (text) => {
        const cut = (a, b) => { if (!text.includes(a)) throw new Error(`nothing to break: ${a}`); return text.replace(a, b); };
        if (E.BREAK === "plain-worker") return readFileSync(new URL("../tools/pages/worker.js", import.meta.url), "utf8") + "\\n// other";
        if (E.BREAK === "old-stays") return cut("await (await open()).delete(it);", "");
        if (E.BREAK === "never-takes-over") return cut("self.skipWaiting()", "0");
        if (E.BREAK === "no-way-on-offline") return cut("if (to && (await kept(to))) return Response.redirect(to);", "");
        return `${text}\nself.addEventListener("message", (e) => { if (e.data?.who) e.ports[0].postMessage("new"); if (e.data?.keep) fetch(SCOPE + "said/new/" + Date.now()); });`;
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
'''
if sys.argv[1] == "last":
    sub('    if (time !== "before") return { path };\n', site.replace('if (time === "since") {', 'if (time !== "before") {'))
else: sub('    if (time === "since") return { path };\n', site)
sub("async function moved(browser, {", "async function moved(browser, { n = 0,")
sub('whole: readFileSync(new URL("../tools/pages/worker.js", import.meta.url)) };', 'whole: readFileSync(new URL("../tools/pages/worker.js", import.meta.url), "utf8") + `\\nself.addEventListener("message", (e) => { if (e.data?.who) e.ports[0].postMessage("old"); if (e.data?.keep) fetch(SCOPE + "said/old/" + Date.now()); });` };')
sub('  const { server: its, base: home } = await serve((path) => {\n', '  const diary = [], t0 = Date.now(), note = (w) => diary.push(`${((Date.now() - t0) / 1000).toFixed(2)} ${w}`);\n  const { server: its, base: home } = await serve((path) => {\n    if (path.includes("said/")) { note(`${path.split("/").at(-2)} worker hears keep`); return { path, none: true }; }\n    if (path.endsWith("sw.js") || path.endsWith("bloch/")) note(`asked for ${path.slice(AT.length)} ${time}`);\n')
sub('    await page.addInitScript(lowest);\n    await go(old);', '    await page.addInitScript(lowest);\n    page.on("console", (m) => m.text().startsWith("POST") && note(m.text()));\n    await page.addInitScript(() => { const was = ServiceWorker.prototype.postMessage; ServiceWorker.prototype.postMessage = function (m, ...rest) { if (m?.keep) { console.log(`POST keep to a worker that is ${this.state}`); this.addEventListener("statechange", () => console.log(`POST that worker is now ${this.state}`)); } return was.call(this, m, ...rest); }; navigator.serviceWorker?.addEventListener("controllerchange", () => console.log("POST the page has another worker")); });\n    await go(old);')
sub('  } catch (e) { wrong.push(e.message); }\n  await page.screenshot({ path: join(shots, "moved', '  } catch (e) { wrong.push(e.message); }\n  if (wrong.length || process.env.DIARY) console.log(`  run ${n} diary:\\n        ${diary.join("\\n        ")}`);\n  await page.screenshot({ path: join(shots, "moved')
state = '''page.evaluate(async () => { const { installing, waiting, active } = await navigator.serviceWorker.getRegistration(); const who = (it) => it ? new Promise((done) => { const c = new MessageChannel(); c.port1.onmessage = ({ data }) => done(`${data} ${it.state}`); it.postMessage({ who: 1 }, [c.port2]); setTimeout(() => done(`? ${it.state}`), 2000); }) : "-"; return `installing ${installing?.state ?? "-"}, waiting ${waiting?.state ?? "-"}, active ${await who(active)}`; })'''
if sys.argv[1] == "old": sub("    await renewed();\n", "")
sub("    await go(now); // the new worker", f"    const at1 = await {state};\n    if (process.env.STATES) console.log(`  run ${{n}}: at the second visit ${{at1}}`);\n    await go(now); // the new worker")
sub('''and nothing is left at the old one");\n''', f'''and nothing is left at the old one");\n''')
first = "moved" if sys.argv[1] == "last" else "since"
sub(f'''    time = "{first}";\n    await go(`${{old}}?from=before`);''', f'''    time = "since";
    if (process.env.PROBE) {{
      await go("");
      await wait(+process.env.PROBE);
      const s1 = await {state};
      await renewed();
      const words = () => page.evaluate(() => {{ const b = document.querySelector(".kits .keep"); return `${{b.hidden ? "hidden" : b.disabled ? "greyed" : "ready"}} | ${{document.querySelector(".kits .kept").textContent}}`; }});
      const all = [`at ${{process.env.PROBE}} ms ${{s1}}`, `before: ${{await words()}}`];
      await page.evaluate(() => document.querySelector(".kits .keep").click());
      for (let i = 0; i < 40; i++) {{ await wait(1000); const it = await words(); if (all.at(-1) !== it) all.push(it); }}
      await go("");
      await wait(2500);
      all.push(`after a reload: ${{await words()}}`);
      await page.evaluate(() => document.querySelector(".kits .keep").click());
      await wait(15000);
      all.push(`and pressed again: ${{await words()}}`);
      throw new Error(`PROBE ${{all.join("\\n        ")}}`);
    }}
    await go(`${{old}}?from=before`);''')
sub('''  await page.screenshot({ path: join(shots, "moved-desktop.png") })''', '''  if (process.env.HEAL && wrong.length && time === "since") {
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
  await page.screenshot({ path: join(shots, "moved-desktop.png") })''')
sub('''  trouble.push(...wrong);
  await context.close();
  its.close();
}
/** What a visitor''', '''  trouble.push(...wrong);
  await context.close();
  its.close();
  return wrong;
}
/** What a visitor''')
sub("  const its = createServer((ask, answer) => {\n", "  const its = createServer(async (ask, answer) => {\n    if (ask.url.endsWith('sw.js')) await wait(+(process.env.SWSLOW ?? 0));\n")
if sys.argv[1] == "never": sub("    await wait(2500); // by then the worker is there\n", "    await wait(2500);\n    if (where === context) await page.waitForFunction(() => navigator.serviceWorker.controller, null, { timeout: 45000 });\n")
sub("  for (const name of names) {\n", '''  if (process.env.SWSLOW) { await lasts(engine, browser, options, { lowest, drawn, say: (it) => say(it.split("\\n").map((x) => x.slice(0, 300)).join("\\n")) }); return browser.close(); }
  if (engine !== "chromium") return browser.close();
  {
    const runs = +(process.env.RUNS ?? 1), par = +(process.env.PAR ?? 1);
    let next = 0, bad = 0, longest = 0;
    await Promise.all(Array.from({ length: par }, async () => { while (next < runs) { const n = ++next, t = Date.now(); const wrong = await moved(browser, { n, lowest, drawn, say: (line) => say(line.split("\\n").map((it) => it.slice(0, 260)).join("\\n")) }); longest = Math.max(longest, Date.now() - t); if (wrong.length) bad++; } }));
    console.log(`RESULT ${process.env.TRIAL}: ${runs - bad} of ${runs} passed, longest ${(longest / 1000).toFixed(1)} s`);
    await browser.close();
    return;
  }
  for (const name of names) {
''')
sub("  page.on(\"pageerror\", (e) => wrong.push(`error: ${e.message}`));\n  page.on(\"framenavigated\"", """  const open = new Map(), short = (r) => `${r.serviceWorker() ? "by a worker: " : ""}${r.url().replace(home, "")}`;
  context.on("request", (r) => { open.set(r, ((Date.now() - t0) / 1000).toFixed(2)); });
  for (const end of ["requestfinished", "requestfailed"]) context.on(end, (r) => { if (time === "since" && /thumbs|files.json/.test(r.url())) note(`${end} ${short(r)} begun ${open.get(r)}`); open.delete(r); });
  page.on("pageerror", (e) => wrong.push(`error: ${e.message}`));
  page.on("framenavigated\"""")
sub("  if (wrong.length || process.env.DIARY) console.log(", """  if (wrong.length && time === "since") {
    for (const [r, at] of open) note(`STILL OPEN since ${at}: ${short(r)}`);
    note(await Promise.race([wait(3000).then(() => "no answer from the page"), page.evaluate(() => JSON.stringify({ at: location.pathname, state: document.readyState, drawn: !!document.querySelector(".demo .stage canvas"), images: [...document.images].filter((it) => !it.complete).map((it) => `${it.src} ${it.loading}`), fonts: document.fonts.status })).catch((e) => e.message)]));
  }
  if (wrong.length || process.env.DIARY) console.log(""")
sub("    if (path.endsWith(\"sw.js\")", "    if (time === \"since\" && /thumbs|files.json/.test(path)) note(`server is asked for ${path.slice(AT.length)}`);\n    if (path.endsWith(\"sw.js\")")
open(f"tests/trial-{sys.argv[1]}.mjs", "w").write(s)
