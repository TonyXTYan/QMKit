// What docs/embed.md and docs/settings.md tell other people to copy: every address, script and slide in them is run here, in page.mjs in
// place of a browser. And what a frame that is on somebody's page already relies on: no demo, setting or value that has been public goes.
//
//     node tests/docs/embed.test.mjs             needs nothing but Node
//     node tests/docs/embed.test.mjs --write     adds what is new to tests/docs/public-names.json. It never takes anything out

import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import vm from "node:vm";
import { frames, parse, run, settle } from "../js/page.mjs";
import { demos, find } from "../../demos/all.js";
import { component } from "../../demos/texcast.js";
import { settle as settled } from "../../demos/kit/define.js";
import { turnTo, wheel } from "../../demos/kit/colour.js";
import { OWN, PARTS, read } from "../../demos/kit/given.js";
import { embed } from "../../tools/pages.mjs";
import { LIST, list } from "../../tools/docs/settings.mjs";

const root = fileURLToPath(new URL("../..", import.meta.url));
const at = (file) => readFileSync(join(root, file), "utf8");
const pages = { "docs/embed.md": at("docs/embed.md"), "docs/settings.md": at("docs/settings.md").replace(LIST, () => list()), "docs/start.md": at("docs/start.md") };
const blocks = (page, lang) => [...pages[page].matchAll(new RegExp(`^\`\`\`${lang}(?: \\w+)?\\n([\\s\\S]*?)^\`\`\`$`, "gm"))].map((m) => m[1]);
const everything = Object.values(pages).join("\n");

const NAMES = join(root, "tests/docs/public-names.json");
const now = Object.fromEntries(demos.map((d) => [d.name, ({
  ...Object.fromEntries(Object.entries(d.former ?? {}).map(([k, was]) => [k, typeof was === "function" ? "number" : Object.keys(was)])), ...Object.fromEntries(Object.entries(d.params).map(([k, p]) => [k, p.kind === "range" ? "number" : p.options.map(([v]) => v)])),
})]));
const line = (settings) => `{ ${Object.entries(settings).map(([k, v]) => `"${k}": ${JSON.stringify(v)}`).join(", ")} }`;
if (process.argv.includes("--write")) {
  const all = JSON.parse(at("tests/docs/public-names.json"));
  for (const [demo, settings] of Object.entries(now)) {
    all[demo] ??= {};
    for (const [k, v] of Object.entries(settings)) all[demo][k] = Array.isArray(v) && Array.isArray(all[demo][k]) ? [...new Set([...all[demo][k], ...v])] : all[demo][k] ?? v;
  }
  writeFileSync(NAMES, `{\n${Object.entries(all).map(([demo, settings]) => `  "${demo}": ${line(settings)}`).join(",\n")}\n}\n`);
}

test("every address for a frame leads to a demo, and every setting in it is one that the demo takes", () => {
  const found = [...everything.matchAll(/https:\/\/tonyxtyan\.github\.io\/QMKit\/embed\/([\w-]*)\/?(\?[^"}\s]*)?/g)];
  assert.ok(found.length >= demos.length + 4);
  for (const [address, name, search = ""] of found) {
    assert.ok(find(name), address);
    assert.deepEqual(read(find(name), search).wrong, [], address);
  }
});

const { start } = await (parse("<body></body>"), import("../../demos/embed.js"));
/** Opens the page for a frame at an address, and lets it run for a moment. */
const open = async (name, search = "") => {
  parse(embed(find(name), "../../demo/"));
  const said = [];
  const { warn } = console;
  console.warn = (text) => said.push(text);
  const view = start(find(name), document.body, search);
  console.warn = warn;
  settle([document.querySelector(".stage")]);
  await run(4);
  return { view, said, body: document.body };
};

test("the page for a frame shows every demo, with its buttons and the way to its own page", async () => {
  for (const { name, bare, title } of demos) {
    const { view, said, body } = await open(name);
    assert.deepEqual(said, []);
    assert.equal(body.querySelectorAll("canvas").length, 1, name);
    assert.equal(body.querySelectorAll(".qmkit-buttons").length > 0, !bare, name);
    assert.equal(body.querySelectorAll("form").length, 0);
    assert.equal(body.querySelector("footer a").attributes.href, `../../demo/${name}/`);
    assert.ok(body.querySelector("footer").textContent.includes(title.split("&")[0]));
    assert.ok(view.playing, name);
    const pause = body.querySelectorAll("button").find((b) => b.textContent === "Pause");
    pause.click();
    assert.ok(!view.playing && pause.textContent === "Play", `${name} can be stopped and started`);
    view.destroy();
    assert.equal(frames.size, 0);
  }
});

test("an address sets the demo up, and says what shows around it", async () => {
  const { view, body } = await open("tunnelling", "?height=8&time=0.4&theme=light&controls=on&caption=on&buttons=off&link=off&yaw=90&above=1");
  await run(60, () => view.t === 0.4);
  assert.deepEqual([view.params.height, view.t, view.playing, view.theme.name, body.dataset.theme], [8, 0.4, false, "light", "light"]);
  assert.ok(Math.abs(view.main.table.yaw - Math.PI / 2) < 1e-12 && view.main.table.above === 1);
  assert.equal(body.querySelectorAll(".qmkit-buttons").length, 0);
  assert.equal(body.querySelector("footer").hidden, true);
  assert.equal(body.querySelector(".qmkit-caption").textContent, view.caption);
  const slider = body.querySelector('[data-param="height"]');
  slider.value = "3";
  slider.fire("input");
  assert.equal(view.params.height, 3);
  view.destroy();
  const still = await open("tunnelling", "?play=off");
  assert.equal(still.view.playing, false);
  still.view.destroy();
  for (const [search, n] of [["?play=off", 1], ["?buttons=off", 0], ["?buttons=on", 2]]) {
    const { view, body } = await open("carpet", search);
    assert.equal(body.querySelector("main").querySelectorAll("button").length, n, `the carpet, which has none on its picture, with ${search}`);
    view.destroy();
  }
  assert.equal(read(find("bell"), "?picture=stage;seed=3;quality=80").options.seed, 3, "a ; does as well as an &");
});

test("a frame can stay at a time while its settings change, and can have the advanced part", async () => {
  const { view, body } = await open("cat", "?time=0.5&stay=on&controls=on&advanced=on&detail=80");
  await run(60, () => view.probing !== null);
  assert.deepEqual([view.probing, view.t, view.params.detail], [0.5, 0.5, 80]);
  view.set({ alpha: 1 });
  await view.settled();
  assert.deepEqual([view.t, view.playing], [0.5, false]);
  assert.deepEqual(body.querySelectorAll(".more details").map((d) => d.className), ["advanced", "saving"]);
  view.destroy();
  const slow = await open("tunnelling", "?time=0.1&stay=on");
  await slow.view.settled();
  assert.deepEqual([slow.view.t, slow.view.probing > 0], [0.1, true]);
  slow.view.destroy();
  for (const [name, search] of [["bowling", "?time=0.5&stay=on"], ["cat", "?stay=on"]]) {
    const { view, said } = await open(name, search);
    assert.deepEqual([view.probing, said], [null, []], `${name} ${search}`);
    view.destroy();
  }
});

test("a setting that has another name now is still understood by its old one, in an address and in code", () => {
  const fluid = find("quantum-fluid");
  const near = (params) => assert.ok(Math.abs(params.healing - 0.6732) < 1e-3, JSON.stringify(params));
  near(read(fluid, "density=10&squeeze=8").options.params);
  near(settled(fluid, { density: "10", squeeze: "8" }));
  assert.equal(read(fluid, "density=60").wrong.length, 0);
  assert.equal(read(fluid, "density=many").wrong.length, 1);
  assert.equal(settled(fluid, { density: 10, healing: 0.5 }).healing, 0.5);
});

test("nothing in an address stops a demo: what it does not know is passed over, and told", async () => {
  const { view, said } = await open("tunnelling", "?height=99&gone=1&shape=moon&energy=&size=thick&time=soon&theme=pink&picture=chart&seed=x&yaw=&utm_source=a&%&=");
  assert.equal(view.params.height, 16, "the nearest end of its range");
  assert.deepEqual([view.params.shape, view.params.energy, view.params.size, view.playing, view.theme.name], ["wall", 4.5, 0.5, true, "dark"]);
  for (const word of ["gone", "moon", "size", "soon", "pink", "chart", "utm_source"]) assert.ok(said.some((text) => text.includes(word)), word);
  assert.ok(said.every((text) => text.startsWith("QMKit, tunnelling: ")));
  view.destroy();
  for (const search of ["?__proto__=1", "?constructor=1", "?time=-5", "?time=Infinity", "?picture=toString"]) (await open("bell", search)).view.destroy();
});

test("a reader can switch colours, contrast, animation and units under the picture", async () => {
  const names = (body) => body.querySelectorAll(".switches legend").map((e) => e.textContent);
  const press = (body, words, at) => {
    const set = body.querySelectorAll(".switches fieldset").find((e) => e.querySelector("legend").textContent === words);
    const input = set.querySelectorAll("input")[at];
    for (const it of set.querySelectorAll("input")) it.checked = it === input;
    input.fire("input");
  };
  const { view, body } = await open("tunnelling");
  const [button, menu] = [body.querySelector("footer .look"), body.querySelector(".switches")];
  assert.ok(!button.hidden && menu.hidden);
  button.click();
  assert.ok(!menu.hidden && button.attributes["aria-expanded"] === "true");
  assert.deepEqual(names(body), ["Colours", "Contrast", "Animation", "Phase", "Units"]);
  assert.deepEqual(menu.querySelectorAll("input").filter((it) => it.checked).map((it) => it.value ?? "").slice(0, 4), ["dark", "usual", "on", "usual"], "as the address had it");
  press(body, "Colours", 1);
  assert.deepEqual([view.theme.name, body.dataset.theme], ["light", "light"]);
  press(body, "Contrast", 2);
  assert.deepEqual([view.theme.name, body.dataset.theme], ["light-contrast", "light-contrast"]);
  press(body, "Animation", 1);
  assert.equal(view.playing, false);
  view.play();
  assert.equal(menu.querySelectorAll("input").find((it) => it.name === "switches-Animation" && it.checked).value, "on", "Play on the picture is the same switch");
  press(body, "Units", 2);
  assert.equal(view.units.system, "si");
  press(body, "Phase", 1);
  assert.equal(wheel(), "safe");
  turnTo("usual");
  body.fire("keydown", { key: "Escape" });
  assert.ok(menu.hidden && document.activeElement === button);
  button.click();
  body.querySelector("main").fire("pointerdown");
  assert.ok(menu.hidden, "a press on the picture closes it");
  view.destroy();
  assert.equal(body.querySelector(".switches"), null);

  // [address, whether the circle is there, the link, the line under the picture]
  for (const [search, circle, link, line] of [["?switches=off", false, true, true], ["?link=off", false, false, false], ["?link=off&switches=on", true, false, true]]) {
    const it = await open("bell", search);
    const foot = it.body.querySelector("footer");
    assert.deepEqual([!foot.querySelector(".look").hidden, Boolean(it.body.querySelector(".switches")), !foot.querySelector("a").hidden, !foot.hidden], [circle, circle, link, line], search);
    it.view.destroy();
  }
  const formed = await open("tunnelling", "?controls=on");
  assert.ok(!names(formed.body).includes("Units"), "the rows for units are among the settings already");
  formed.view.destroy();
});

test("a frame can go by what the reader's device asks for", async () => {
  const usual = globalThis.matchMedia;
  const told = [];
  let asks = ["light"];
  const media = (query) => ({ matches: asks.some((it) => query.includes(it)), addEventListener: (_, f, { signal }) => (told.push(f), signal.addEventListener("abort", () => told.splice(told.indexOf(f), 1))) });
  try {
    globalThis.matchMedia = media;
    for (const bare of ["", "&switches=off", "&link=off"]) {
      asks = ["light"];
      const { view, said, body } = await open("bell", `?theme=device${bare}`);
      assert.deepEqual([said, view.theme.name], [[], "light"]);
      for (const [now, name] of [[[], "dark"], [["contrast"], "dark-contrast"], [["light", "contrast"], "light-contrast"]]) {
        asks = now;
        for (const f of told) f();
        assert.deepEqual([view.theme.name, body.dataset.theme], [name, name], `and follows it when that changes${bare && `, with ${bare}`}`);
      }
      view.destroy();
      assert.equal(told.length, 0, "until it is gone");
    }
    assert.equal((await open("bell", "?theme=light")).view.theme.name, "light", "an address that names a style has it on every device");
  } finally {
    globalThis.matchMedia = usual;
  }
});

test("where a setting has a name that every demo can be told, as play in bowling, both work", async () => {
  const shared = demos.flatMap((demo) => [...OWN, ...PARTS].filter((name) => name in demo.params).map((name) => [demo, name]));
  assert.deepEqual(shared.map(([demo, name]) => `${demo.name} ${name}`), ["eigenstates sound", "bowling play"], "give a new setting a name of its own");
  // Of these the sandbox's is its own switch for what the shared name does, so that works as it does for any other demo.
  assert.equal(find("eigenstates").sound.setting, "sound");
  for (const name of ["bell", "eigenstates"]) for (const on of [true, false]) assert.deepEqual(read(find(name), `?sound=${on ? "on" : "off"}`).options, { params: {}, sound: on });
  for (const [search, on] of [["", false], ["?sound=on", true]]) {
    for (const name of ["bell", "eigenstates"]) {
      const { view } = await open(name, search);
      assert.equal(view.sound, on, `${name}${search}`);
      view.destroy();
    }
  }
  assert.deepEqual(read(find("bowling"), "?play=split").options, { params: { play: "split" } });
  assert.deepEqual(read(find("bowling"), "?play=off").options, { params: {}, play: false });
  const { params } = await import("../../demos/bowling.js").then((m) => m.default);
  assert.ok(!params.play.options.some(([v]) => ["on", "off", "yes", "no"].includes(v)));
  const box = { width: 88, height: 56 };
  const [split, game] = ["split", "game"].map((play) => component(find("bowling")).svg({ play, time: "0" }, box));
  assert.notEqual(split, game, "on a slide too");
});

test("the whole page in the guide runs from one script, follows its slider and shows its number", async () => {
  const [page] = blocks("docs/embed.md", "html").filter((text) => text.startsWith("<!DOCTYPE"));
  parse(page);
  assert.match(page, /<script src="qmkit-demos\.js">/);
  vm.runInThisContext(at("dist/qmkit-demos.js"));
  globalThis.window = globalThis;
  vm.runInThisContext(`{${/<script>([\s\S]*?)<\/script>/.exec(page)[1]}}`);
  const wave = document.getElementById("wave");
  settle([wave]);
  await run(60, () => parseFloat(document.getElementById("past").textContent) > 1);
  const past = parseFloat(document.getElementById("past").textContent);
  assert.ok(past > 1 && past < 60, `${past}% past the wall`);
  const slider = document.getElementById("height");
  slider.value = "16";
  slider.fire("input");
  await run(3);
  assert.ok(wave.querySelectorAll("button").length >= 2);
  assert.ok(parseFloat(document.getElementById("past").textContent) < past, "a new wall is a new run");
  settle([]);
});

test("each line of script and each component in the two pages takes the settings it is given", () => {
  const box = { width: 88, height: 56 };
  const pick = (text) => Object.fromEntries(text.split(",").filter(Boolean).map((pair) => pair.split("=")));
  let slides = 0;
  for (const page of ["docs/embed.md", "docs/settings.md"]) {
    for (const text of blocks(page, "latex")) {
      for (const [, options, name] of text.matchAll(/\\Component\[([\s\S]*?)\]\{qmkit-([\w-]+)\}/g)) {
        const values = pick(/params=\{(.*?)\}/.exec(options)[1]);
        const steps = [...options.matchAll(/at=\{\d+\}\{(.*?)\}/g)].map((m) => pick(m[1]));
        for (const step of [{}, ...steps]) {
          const { duration, ...more } = step;
          Object.assign(values, more);
          assert.ok(find(name), name);
          const known = read(find(name), new URLSearchParams(values).toString());
          assert.deepEqual(known.wrong, [], name);
        }
        if (page === "docs/embed.md") assert.match(component(find(name)).svg(values, box), /^<svg/);
        slides++;
      }
    }
  }
  assert.equal(slides, demos.length + 1);
  const mounted = blocks("docs/settings.md", "js").map((text) => vm.runInNewContext(text, { element: null, QMKitDemos: { mount: (_, name, { params }) => [name, params] } }));
  assert.deepEqual(mounted.map(([name]) => name), demos.map((d) => d.name));
  for (const [name, params] of mounted) for (const [k, v] of Object.entries(params)) assert.equal(find(name).params[k].value, v, `${name} ${k}`);
});

test("the command for a still writes one", () => {
  const [command] = blocks("docs/embed.md", "sh").filter((text) => text.startsWith("node "));
  const [, code, file] = /^node -e '(.*)' > ([\w.]+)$/.exec(command.trim());
  const folder = mkdtempSync(join(tmpdir(), "qmkit-still-"));
  try {
    writeFileSync(join(folder, "qmkit-demos.js"), at("dist/qmkit-demos.js"));
    const svg = execFileSync(process.execPath, ["-e", code], { cwd: folder, encoding: "utf8", maxBuffer: 1e8 });
    assert.match(svg, /^<svg [^>]*width="880" height="550"/);
    assert.equal(file, "bowling.svg");
  } finally {
    rmSync(folder, { recursive: true });
  }
});

test("a demo, a setting or a value that has been public stays, because frames, slides and links use it", () => {
  for (const [demo, settings] of Object.entries(JSON.parse(readFileSync(NAMES, "utf8")))) {
    assert.ok(now[demo], `there is no demo called ${demo} any more`);
    for (const [name, values] of Object.entries(settings)) {
      assert.ok(now[demo][name], `${demo} has no setting called ${name} any more`);
      if (values === "number") assert.equal(now[demo][name], "number", `${demo}: ${name} is no longer a number`);
      else for (const value of values) assert.ok(now[demo][name].includes(value), `${demo}: ${name} can no longer be ${value}`);
    }
  }
});
