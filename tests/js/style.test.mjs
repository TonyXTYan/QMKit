// One place for the look: demos/kit/style.js. That every style there is whole and works on every picture and page, that a page changes from one
// to another, and that no other file has colours of its own.
//
//     node tests/js/style.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { inflateSync } from "node:zlib";
import vm from "node:vm";
import { $, parse, run as pass, settle } from "./page.mjs";
import { demos, mount, still } from "../../demos/index.js";
import { DEFAULT, linear, photo, themeOf, themes } from "../../demos/kit/style.js";
import { style } from "../../demos/apart.js";
import { mapOf } from "../../demos/kit/maps.js";
import { GLSL_COLOUR, css, phaseColour, turnTo, wheel } from "../../demos/kit/colour.js";
import { rated, shift } from "../../demos/kit/shift.js";
import { asked, button, dressed, printed, sheet } from "../../tools/look.mjs";
import { XR, embed, grid, page } from "../../tools/pages.mjs";

const root = fileURLToPath(new URL("../..", import.meta.url));
const read = (file) => readFileSync(join(root, file), "utf8");
const own = { cream: { ...themes.light, paper: "#f6e8c8" }, navy: { ...themes.dark, paper: "#102040" } };

test("a style is whole, says itself whether it is light, and may leave out what others follow from", () => {
  assert.equal(DEFAULT, "dark", "pages elsewhere count on it");
  const names = Object.keys(themes.dark).sort();
  for (const it of [...Object.values(themes), ...Object.values(own).map(themeOf)]) {
    assert.deepEqual(Object.keys(it).sort(), names);
    assert.ok(Object.values(it).every((v) => v !== undefined));
  }
  assert.deepEqual([themes.dark.light, themes.light.light, themeOf(own.cream).light, themeOf(own.navy).light], [false, true, true, false]);
  assert.deepEqual([linear("#000000"), linear("#ffffff")], [[0, 0, 0], [1, 1, 1]], "exactly");
  assert.equal(themeOf(own.cream), themeOf(own.cream), "the same object is the same style, so a picture is not worked out again");
  assert.notEqual(themeOf(own.navy).name, "dark", "and never goes by the name of the one it was made from");
  const { paper, ink, strong, soft, bar, rule, line, well } = themes.light;
  const least = themeOf({ paper, ink, strong, soft, bar, rule, line, well });
  assert.ok(least.light && least.text === ink && least.look.strength === themes.light.look.strength);
  assert.throws(() => themeOf({ ...themes.dark, paper: "navy" }), /written as #rrggbb, not "navy"/);
  assert.throws(() => themeOf("blue"), /theme can be dark or light or dark-contrast or light-contrast, not "blue"/);
  assert.throws(() => themeOf("constructor"), /theme can be/);
});

test("with more contrast every word and line of a picture stands out, and a page has the same greys", () => {
  const seen = (hex) => linear(hex).reduce((n, v, k) => n + v * [0.2126, 0.7152, 0.0722][k], 0);
  const apart = (a, b) => (Math.max(seen(a), seen(b)) + 0.05) / (Math.min(seen(a), seen(b)) + 0.05);
  const css = read("tools/pages/contrast.css");
  for (const name of ["dark", "light"]) {
    const it = themes[`${name}-contrast`];
    assert.deepEqual([it.light, it.paper], [name === "light", themes[name].paper]);
    for (const word of ["ink", "strong", "text", "soft"]) for (const under of ["paper", "well", "panel", "code"]) assert.ok(apart(it[word], it[under]) >= 10, `${name}: ${word} on ${under}`);
    for (const line of ["bar", "rule", "line", "mid", "trough", "grain", ...["apart", "matter", "carriers", "colours", "steps"].flatMap((of) => it[of].map((_, k) => [of, k]))]) {
      const hex = Array.isArray(line) ? it[line[0]][line[1]] : it[line];
      assert.ok(apart(hex, it.paper) >= 3, `${name}: ${line} ${apart(hex, it.paper)}`);
    }
    const page = Object.fromEntries([...css.split("\n").find((l) => l.includes("--ink") && l.includes('"light"') === (name === "light")).matchAll(/--(\w+): (#\w{6})/g)].map((m) => [m[1], m[2]]));
    assert.deepEqual(page, { ink: it.ink, text: it.text, strong: it.strong, soft: it.soft, line: it.line, edge: it.rule, mid: it.mid, trough: it.trough, well: it.well, panel: it.panel, code: it.code });
  }
});

test("a lab's picture takes the contrast of its page", () => {
  const was = document.documentElement;
  const says = (dataset) => (document.documentElement = { dataset }, style());
  try {
    assert.deepEqual([says({ theme: "dark", contrast: "false" }), says({ theme: "light", contrast: "true" }), says({ theme: "dark", contrast: "true" }), says({ theme: "light" }), says({})],
      ["dark", "light-contrast", "dark-contrast", "light", undefined]);
  } finally {
    document.documentElement = was;
  }
});

// What the three common kinds of colour blindness make of linear light: Machado, Oliveira and Fernandes, IEEE Trans. Vis. Comput. Graph. 15, 1291 (2009).
const SEEN = {
  protan: [[0.152286, 1.052583, -0.204868], [0.114503, 0.786281, 0.099216], [-0.003882, -0.048116, 1.051998]], deutan: [[0.367322, 0.860646, -0.227968], [0.280085, 0.672501, 0.047413], [-0.01182, 0.04294, 0.968881]],
  tritan: [[1.255528, -0.076749, -0.178779], [-0.078411, 0.930809, 0.147602], [0.004733, 0.691367, 0.3039]], anyone: [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
};
const oklab = (rgb) => {
  const by = (m, v) => m.map((row) => row.reduce((n, x, k) => n + x * v[k], 0));
  const lms = by([[0.4122214708, 0.5363325363, 0.0514459929], [0.2119034982, 0.6806995451, 0.1073969566], [0.0883024619, 0.2817188376, 0.6299787005]], rgb.map((v) => Math.max(v, 0))).map(Math.cbrt);
  return by([[0.2104542553, 0.793617785, -0.0040720468], [1.9779984951, -2.428592205, 0.4505937099], [0.0259040371, 0.7827717662, -0.808675766]], lms);
};
test("hues that a picture tells things apart by are different colours to everyone", () => {
  for (const [name, it] of Object.entries(themes)) {
    for (const [what, hues, least] of [["apart", it.apart, 0.145], ["colours", it.colours, 0.145], ["the seven", [...it.matter, ...it.carriers], 0.098]]) {
      for (const eye of Object.values(SEEN)) {
        const all = hues.map((hex) => oklab(eye.map((row) => row.reduce((n, x, k) => n + x * linear(hex)[k], 0))));
        all.forEach((a, i) => all.slice(i + 1).forEach((b, j) => {
          const far = Math.hypot(...a.map((v, k) => v - b[k]));
          assert.ok(far > least, `${name}, ${what}: ${hues[i]} and ${hues[i + 1 + j]} are ${far.toFixed(3)} apart`);
        }));
      }
    }
  }
});

test("light whose pitch went up fourfold, stayed or fell to a quarter is three colours to everyone, and so are clocks that run fully, half and hardly", () => {
  const seen = (text, eye) => oklab(eye.map((row) => row.reduce((n, x, k) => n + x * linear(`#${text.match(/\d+/g).slice(0, 3).map((v) => (+v).toString(16).padStart(2, "0")).join("")}`)[k], 0)));
  for (const [name, theme] of Object.entries(themes)) for (const [who, eye] of Object.entries(SEEN)) {
    for (const [what, all] of [["pitch", [4, 1, 0.25].map((D) => shift(D, theme))], ["pitch by a little", [1.5, 1, 1 / 1.5].map((D) => shift(D, theme))], ["clock", [1, 0.55, 0.05].map((rate) => rated(theme, rate))]]) {
      all.forEach((one, i) => all.slice(i + 1).forEach((other) => {
        const far = Math.hypot(...seen(one, eye).map((v, k) => v - seen(other, eye)[k]));
        assert.ok(far > (what === "pitch by a little" ? 0.04 : 0.08), `${name}, ${who}, ${what}: ${one} and ${other} are ${far.toFixed(3)} apart`);
      }));
    }
  }
});

test("a heat map gets steadily lighter or darker, to everyone, so that more is never taken for less", () => {
  for (const [look, theme] of Object.entries(themes)) for (const name of ["lipari", "heat", "ink"]) for (const [who, eye] of Object.entries(SEEN)) {
    const map = mapOf(name, theme), hex = (i) => `#${[0, 1, 2].map((k) => map[3 * i + k].toString(16).padStart(2, "0")).join("")}`;
    const light = Array.from({ length: 16 }, (_, i) => oklab(eye.map((row) => row.reduce((n, x, k) => n + x * linear(hex(17 * i))[k], 0)))[0]);
    const up = Math.sign(light.at(-1) - light[0]);
    light.slice(1).forEach((l, i) => assert.ok(up * (l - light[i]) > 0.008, `${name} on ${look}, ${who}: step ${i + 1} of 15 changes the lightness by ${(up * (l - light[i])).toFixed(3)}`));
  }
});

test("phases a quarter turn or more apart are different colours to everyone on the safe wheel, and the usual one is as it was", () => {
  assert.equal(wheel(), "usual");
  assert.equal(css(phaseColour(1, 0)), "rgb(241 142 174)");
  /** The least that two phases at least a quarter turn apart differ, to somebody. */
  const least = (who) => {
    const all = Array.from({ length: 48 }, (_, i) => oklab(SEEN[who].map((row) => row.reduce((n, x, k) => n + x * phaseColour(Math.cos((i * Math.PI) / 24), Math.sin((i * Math.PI) / 24))[k], 0))));
    return Math.min(...all.flatMap((it, i) => all.filter((_, j) => Math.min(Math.abs(i - j), 48 - Math.abs(i - j)) >= 12).map((other) => Math.hypot(...it.map((v, k) => v - other[k])))));
  };
  // The shader's own lines, up to its last step, against the function.
  const lines = /vec2 z\) \{([\s\S]*?)return/.exec(GLSL_COLOUR)[1].replaceAll("float ", "let ");
  const shader = new Function("safeWheel", "z", "length", "max", "mix", `${lines} return [l, m, s];`);
  const same = () => {
    for (let t = 0.1; t < 6.3; t += 0.7) {
      const [l, m, s] = shader(wheel() === "safe" ? 1 : 0, { x: 3 * Math.cos(t), y: 3 * Math.sin(t) }, (z) => Math.hypot(z.x, z.y), Math.max, (a, b, u) => a * (1 - u) + b * u);
      const rgb = [4.0767416621 * l - 3.3077115913 * m + 0.2309699292 * s, -1.2684380046 * l + 2.6097574011 * m - 0.3413193965 * s, -0.0041960863 * l - 0.7034186147 * m + 1.707614701 * s];
      phaseColour(Math.cos(t), Math.sin(t)).forEach((v, k) => assert.ok(Math.abs(v - Math.max(rgb[k], 0)) < 1e-9));
      assert.ok(rgb.every((v) => v > -0.02 && v < 1.04), "a colour that a screen has");
    }
  };
  assert.ok(least("deutan") < 0.02, "which is why there are two");
  same();
  turnTo("safe");
  try {
    assert.equal(wheel(), "safe");
    for (const who of Object.keys(SEEN)) assert.ok(least(who) > 0.12, `${who}: ${least(who)}`);
    same();
  } finally {
    turnTo("usual");
  }
  assert.equal(css(phaseColour(1, 0)), "rgb(241 142 174)");
});

/** The pixels of the pictures inside an SVG, as RGB triples in one number each. */
const pixels = (svg) => new Set([...svg.matchAll(/base64,([^"]*)/g)].flatMap(([, text]) => {
  const png = Buffer.from(text, "base64");
  const wide = png.readUInt32BE(16);
  const parts = [];
  for (let i = 8; i < png.length; i += 12 + png.readUInt32BE(i)) if (png.toString("latin1", i + 4, i + 8) === "IDAT") parts.push(png.subarray(i + 8, i + 8 + png.readUInt32BE(i)));
  const raw = inflateSync(Buffer.concat(parts));
  const seen = new Set();
  for (let q = 0; q < raw.length; q++) if (q % (4 * wide + 1) && (q % (4 * wide + 1)) % 4 === 1) seen.add((raw[q] << 16) | (raw[q + 1] << 8) | raw[q + 2]);
  return [...seen];
}));

test("a style may have paper of any colour: no picture leaves a black or a white patch on it", () => {
  // Black whatever the page is: a camera's counts and a spectrum.
  const night = ["ghost", "starlight"];
  for (const demo of demos) {
    if (night.includes(demo.name)) continue;
    const at = { width: 120, height: 80, time: demo.heavy ? 0 : undefined, ...(demo.name === "fourier-flight" && { params: { scene: "gaussian" } }) }; // its portrait has a test of its own
    assert.ok(!pixels(still(demo, { ...at, theme: own.navy })).has(0), `${demo.name} has black pixels on navy`);
    assert.ok(!pixels(still(demo, { ...at, theme: own.cream })).has(0xffffff), `${demo.name} has white pixels on cream`);
  }
});

test("Schrödinger's portrait is never a negative, and the other waves of Fourier flight go with the page", () => {
  assert.deepEqual([photo(themes.dark), photo(themes.light), photo(themeOf(own.cream)), photo(themeOf(own.navy))], [themes.dark, themes.dark, themes.dark, themeOf(own.navy)]);
  const flight = demos.find((demo) => demo.name === "fourier-flight");
  const maps = (params, theme) => [...still(flight, { width: 300, height: 200, time: 60, params, theme }).matchAll(/base64,([^"]*)/g)].map(([, png]) => png);
  for (const shade of ["density", "phase"]) {
    assert.equal(maps({ shade }, "light").length, 3);
    assert.deepEqual(maps({ shade }, "light"), maps({ shade }, "dark"));
    for (const scene of ["gaussian", "two", "vortex", "grating"]) assert.notDeepEqual(maps({ scene, shade }, "light"), maps({ scene, shade }, "dark"));
  }
  assert.match(still(flight, { width: 300, height: 200, theme: "light" }), new RegExp(themes.light.ink), "what is written round the maps is for the page");
});

test("a demo that changes its style looks as one that had it from the start", async () => {
  parse('<body><div id="a"></div><div id="b"></div></body>');
  for (const demo of demos.filter((d) => !d.heavy)) {
    const more = { seed: 3, time: Math.min(Number.isFinite(demo.clock.end) ? demo.clock.end / 3 : 2, 40), worker: false };
    const one = mount($("a"), demo, more);
    const two = mount($("b"), demo, { ...more, theme: "light" });
    settle([$("a"), $("b")]);
    await pass(4);
    let told = 0;
    one.on("theme", () => told++);
    one.theme = "light";
    await pass(2);
    const drawn = ["a", "b"].map((id) => $(id).querySelectorAll("canvas")[0].context);
    const last = drawn.map(({ images, put }) => (images.at(-1)?.context?.put ?? put)?.data);
    assert.equal(told, 1);
    assert.equal(one.theme, themes.light);
    if (last[0] || last[1]) assert.ok(Buffer.compare(Buffer.from(last[0]), Buffer.from(last[1])) === 0, demo.name);
    one.destroy();
    two.destroy();
  }
});

test("a lab that runs takes another wheel of phases at once, and looks as one that had it from the start", async () => {
  parse('<body><div id="a"></div><div id="b"></div></body>');
  // Every picture that was last put on the lab's canvas, not only the one on top.
  const data = (id) => {
    const { images, put } = $(id).querySelectorAll("canvas")[0].context;
    const all = [...new Set(images.map((it) => it?.context).filter((it) => it?.put))].map((it) => it.put.data);
    return Buffer.concat([...all, ...(put ? [put.data] : [])].map((it) => Buffer.from(it)));
  };
  const turned = new Set();
  // Early, late and at the end: some labs draw a picture only then, and some add to one as they go.
  for (const share of [1 / 3, 0.62, 0.97]) {
    const cases = [...demos.filter((d) => !d.heavy).map((demo) => [demo, {}]), [demos.find((d) => d.name === "reference-frames"), { part: "clock" }]];
    for (const [demo, params] of cases) {
      const { end } = demo.clock;
      const more = { seed: 3, params, time: Math.min(Number.isFinite(end) ? end * share : 6 * share, 120 * share), worker: false };
      const one = mount($("a"), demo, more);
      settle([$("a")]);
      await pass(3);
      const was = data("a");
      const { t } = one;
      turnTo("safe");
      try {
        one.theme = "dark";
        const two = mount($("b"), demo, more);
        settle([$("a"), $("b")]);
        await pass(3);
        const [now, fresh] = ["a", "b"].map(data);
        assert.equal(one.t, t);
        assert.ok(now.equals(fresh), `${demo.name} ${JSON.stringify(params)} at ${more.time}`);
        if (!was.equals(now)) turned.add(demo.name);
        two.destroy();
      } finally {
        turnTo("usual");
      }
      one.destroy();
    }
  }
  assert.ok(turned.has("shor"), "the fringes of Shor's lab are looked at");
  assert.ok(turned.size > 14, `${turned.size} labs changed`);
});

/** The page's own part of the look, with just enough of a browser round it. */
function visit(kept, light) {
  const heard = {};
  const on = (type, f) => (heard[type] ??= []).push(f);
  const meta = { content: "" };
  const storage = new Map(Object.entries(kept ?? {}));
  const told = [];
  const device = { matches: light, addEventListener: (_, f) => { device.turn = (now) => { device.matches = now; f(); }; } };
  const page = vm.createContext({
    ...(light !== undefined && { matchMedia: (it) => (it.includes("scheme") ? device : { matches: false }) }),
    document: { documentElement: { dataset: {} }, querySelector: () => meta, querySelectorAll: () => [], addEventListener: on },
    addEventListener: on, CustomEvent: class { constructor(type, { detail }) { Object.assign(this, { type, detail }); } }, dispatchEvent: (e) => told.push([e.type, e.detail]),
    localStorage: kept === null ? { getItem() { throw new Error("no storage"); }, setItem() { throw new Error("no storage"); } } : { getItem: (k) => storage.get(k) ?? null, setItem: (k, v) => storage.set(k, v) },
  });
  vm.runInContext(/<script>([\s\S]*?)<\/script>/.exec(dressed)[1], page);
  return {
    get theme() { return page.document.documentElement.dataset.theme; }, device, meta, storage, told,
    fire: (type, e) => heard[type].forEach((f) => f(e)), pick: (value, name = "colours") => heard.change.forEach((f) => f({ target: { name, value } })),
  };
}

test("a page starts as the device says, wears what was picked before, and passes on what is picked in the menu", () => {
  const first = visit({});
  assert.equal(first.theme, "dark");
  first.pick("light", "area");
  first.pick("plaid");
  assert.equal(first.theme, "dark", "another choice on the page does nothing");
  first.pick("light");
  assert.deepEqual([first.theme, first.meta.content, first.storage.get("qmkit-theme"), first.told], ["light", "#ffffff", "light", [["qmkit-theme", "light"]]]);
  const next = visit(Object.fromEntries(first.storage));
  assert.equal(next.theme, "light");
  assert.deepEqual(next.told, [], "nothing is drawn yet, so there is nothing to tell");
  next.pick("dark");
  assert.equal(next.theme, "dark");
  first.storage.set("qmkit-theme", "dark");
  first.fire("storage", { key: "qmkit-theme", newValue: "dark" });
  assert.equal(first.theme, "dark", "changed in another tab");
  first.storage.set("qmkit-theme", "light");
  first.fire("pageshow", { persisted: true });
  assert.equal(first.theme, "light", "and before the reader came back to this page");
  assert.equal(visit({ "qmkit-theme": "plaid" }).theme, "dark");
  const day = visit({}, true);
  assert.deepEqual([day.theme, day.meta.content, day.storage.size], ["light", "#ffffff", 0], "a device in light, and nothing is kept for it");
  day.device.turn(false);
  assert.deepEqual([day.theme, day.told], ["dark", [["qmkit-theme", "dark"]]], "night falls");
  day.pick("light");
  day.device.turn(false);
  assert.deepEqual([day.theme, visit({ "qmkit-theme": "dark" }, true).theme], ["light", "dark"], "what was picked counts for more than the device");
  day.pick("system");
  assert.deepEqual([day.theme, day.storage.get("qmkit-theme")], ["dark", "system"], "and system goes back to the device");
  const bare = visit(null);
  bare.pick("light");
  assert.equal(bare.theme, "light", "without storage it lasts for this page");
});

test("every page of the site has the button, and a frame goes by its address alone", () => {
  for (const [html, its] of [[grid({ xr: XR }), dressed], [page(demos[0]), dressed]]) {
    assert.equal(html.split(button).length, 2);
    assert.ok(html.indexOf(its) < html.indexOf("</head>") && html.includes(its));
  }
  assert.match(read("demos/gpu/index.html"), /<!-- the look -->[\s\S]*<!-- the bar -->/);
  const frame = embed(demos[0], "../");
  assert.ok(!frame.includes(button) && !frame.includes("localStorage") && frame.includes(asked));
  const worn = (search) => {
    const html = { dataset: {} };
    vm.runInNewContext(/<script>([\s\S]*)<\/script>/.exec(asked)[1], { document: { documentElement: html }, location: { search } });
    return html.dataset.theme;
  };
  assert.deepEqual(["?theme=light", "?a=1&theme=light&b=2", "?theme=light;aim=2", "?theme=dark", "?theme=lighter", "?mytheme=light", ""].map(worn), ["light", "light", "light", undefined, undefined, undefined, undefined]);
});

test("the style sheets have a value for every variable they use, in every style", () => {
  for (const file of ["demos/style.css"]) {
    const css = sheet(join(root, file)) + printed;
    const used = new Set([...css.matchAll(/var\(--([\w-]+)\)/g)].map((m) => m[1]));
    const shared = [...css.matchAll(/^:root \{([^}]*)\}/gm)].map((m) => m[1]).join("");
    for (const name of Object.keys(themes)) {
      const its = new RegExp(`\\[data-theme="${name}"\\] \\{([^}]*)\\}`).exec(css)[1];
      for (const v of used) assert.ok(`${shared}${its}`.includes(`--${v}: `), `${file}: --${v} in ${name}`);
    }
  }
});

test("no other file has colours or fonts of its own", () => {
  const files = ["demos", "demos/kit", "demos/gpu", "xr", "xr/kit", "tools", "tools/docs"].flatMap((folder) => readdirSync(join(root, folder)).filter((f) => /\.(js|mjs|css|html)$/.test(f)).map((f) => `${folder}/${f}`));
  const allowed = {
    "demos/kit/style.js": /./,
    "demos/kit/draw.js": /Style = "#000"/, // what a canvas and an SVG start with
    "tools/xr_film.mjs": /<!DOCTYPE html>|fonts\.googleapis|fonts\.load/, // these two make the recordings in the grid, which are dark
    "tools/thumbs.mjs": /serifFamily/,
    "tools/look.mjs": /fonts\.googleapis/,
    "tools/docs/figures.mjs": /font-family=/, // files that show on GitHub too, where the page's fonts are not
  };
  for (const file of files) {
    read(file).split("\n").forEach((line, i) => {
      if (allowed[file]?.test(line) || /^\s*(\/\/|\/?\*)/.test(line)) return;
      assert.doesNotMatch(line.replace(/&#\d+;|&#\$/g, ""), /(?<![\w&])#(?:[0-9a-f]{3}|[0-9a-f]{6})\b(?!-)|\brgba?\(\s*\d|sans-serif|\bmonospace\b|STIX/i, `${file}:${i + 1}`);
    });
  }
  assert.ok(files.includes("demos/style.css"));
});
