// Writes the pages of the demos' site from demos/all.js: the grid at OUT/index.html and a page for each demo at OUT/<name>/index.html.
// No demo is named here, so a new one needs no change. tools/build_gallery.sh runs it after copying the scripts.
//
//     node tools/pages.mjs OUT                   the pages, and at OUT/<name>/explained/ one that explains each demo
//     node tools/pages.mjs OUT FORWARD           and in FORWARD a page that sends old links, #hydrogen for one, to the new places
//     node tools/pages.mjs OUT FORWARD FRONT     and the grid at FRONT/index.html instead, where OUT/index.html then leads as well,
//                                              and at FRONT/embed/<name>/ each demo by itself, for a frame on another page
//     node tools/pages.mjs OUT FORWARD FRONT WAS   and in WAS, where the demos were before, a page for each that goes on to the new one

import { copyFileSync, existsSync, mkdirSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { dirname, join, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { STORY, defaults } from "../demos/kit/define.js";
import { demos } from "../demos/all.js";
import { css, phaseColour } from "../demos/kit/colour.js";
import { still } from "../demos/kit/still.js";
import { DEFAULT } from "../demos/kit/style.js";
import { html, plain } from "../demos/kit/tex.js";
import { scenes } from "../xr/all.js";
import { ahead } from "./ahead.mjs";
import { labels } from "./courses.mjs";
import { fresh } from "./fresh.mjs";
import { guideOf } from "./guides.mjs";
import { asked, button, circle, dressed, fonts, sheet } from "./look.mjs";
import { media } from "./media.mjs";
import { changes, version } from "./pages/dates.mjs";
import { explained, explainedBar } from "./pages/explained.mjs";
import { FAILED, abstract, bar, barScript, checks, cited, css as shared, dress, failed, finder, foot, intro, introScript, list, listScript, offline, proved, readMore, related, worker } from "./pages/parts.mjs";
import { proofs } from "./proofs.mjs";

/** Other pages of the site that the front page links to: `[address from there, words]`. tests/js/gallery.test.mjs fails if one is missing. */
export const LINKS = [["docs/", "Documentation"]];
/** Pages among the demos that are not demos, each with an index.html and scripts of its own in demos/<name>/. They have a card in the grid. */
export const PAGES = [{ name: "gpu", title: "CPU and GPU benchmark", kind: "utilities", line: "Time six ways to run a wave on your own processor and graphics card." }];

const thumbs = join(dirname(fileURLToPath(import.meta.url)), "../demos/thumbs");
const safe = (text) => String(text).replace(/[&<>"]/g, (c) => `&#${c.charCodeAt(0)};`);
/** The sentence under a demo's picture in the grid: its own `line`, or how it begins to explain itself. */
export const lineOf = (demo) => plain(demo.line || /^.*?[.?!](?=\s|$)/.exec(demo.words.find((w) => w !== STORY) ?? "")?.[0] || demo.title);
export const recorded = (demo) => {
  media();
  return ["mp4", "webp"].every((end) => existsSync(join(thumbs, `${demo.name}.${end}`)));
};

const CODE = ["https://github.com/TonyXTYan/QMKit", "Code"];

const head = ({ title, description, up = "", more = "" }) => `<!DOCTYPE html>
<html lang="en" ${dress("QMKit")}>
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${safe(title)}</title>
<meta name="description" content="${safe(description)}">
${more}${dressed}
${fonts()}
<link rel="stylesheet" href="${up}style.css">
</head>
`;

/** Where to read more about a demo: the part of the documentation about it, or the closest one, where the site has it, and what Lean has proved. `docs` is the way to the documentation. */
export const reading = (demo, docs) => {
  const { to, heading, near } = guideOf(demo.name);
  return {
    docs: docs && { to: `${docs}${to}`, words: heading, near, all: [docs, "All of QMKit's documentation"] },
    proofs: docs && [`${docs}proofs/`, "What is proved for QMKit, and how it is used"],
    lean: proved(new URL("../lean/QMKitChecks/", import.meta.url), "https://github.com/TonyXTYan/QMKit/blob/main/lean/QMKitChecks/", proofs[demo.name]),
    links: docs ? [[`${docs}settings/#${demo.name}`, "Put this lab in your own page or slides"]] : [],
    cite: cited("QMKit", demo.title, version(join(dirname(thumbs), ".."))),
  };
};
/** The page of one demo. Everything but its picture and panel is here already, so main.js only has to start it. `home` is the way to the
 *  grid, and `docs` the one to the documentation, where the site has it: to the part about this demo, and to its settings. */
export const page = (demo, home = "../", docs = "") => `${head({ title: `${demo.title} · QMKit labs`, description: lineOf(demo), up: "../" })}<body data-demo="${demo.name}">

<a class="skip" href="#demo">Skip to the lab</a>
${bar({ kit: "QMKit", read: { ...reading(demo, docs), explained: true }, home, look: button })}

<main id="demo" tabindex="-1">
<section class="demo"></section>
${failed(demo.title)}
${readMore({ ...reading(demo, docs), explained: true })}
</main>
${related({ kit: "QMKit", name: demo.name, card: (name) => card(everything.find((d) => keyOf(d) === name), "../", docs ? "../../xr/" : null) })}
${foot({ kit: "QMKit", links: [...(docs ? [[docs, "Documentation"]] : []), CODE] })}
<noscript><p class="top">${safe(demo.title)}: ${safe(lineOf(demo))} It is worked out in your browser, so it needs JavaScript.</p></noscript>

${barScript()}
${offline(home)}
<script type="module" src="../main.js" ${FAILED}></script>
</body>
</html>
`;

/** The page that explains a demo, in <name>/explained/: what the demo declares about itself, and no script of its own. `home` and `docs` are the ways from there. */
export const explanation = (demo, home = "../../", docs = "") => `${head({ title: `${demo.title}, explained · QMKit labs`, description: `What ${demo.title} shows, how it is worked out, and what it leaves out.`, up: "../../" })}<body>

<a class="skip" href="#explained">Skip to the words</a>
${explainedBar({ title: demo.title, read: reading(demo, docs), look: button })}

${explained({ demo, start: defaults(demo), line: safe(lineOf(demo)), html, docs, read: reading(demo, docs) })}
${foot({ kit: "QMKit", links: [...(docs ? [[docs, "Documentation"]] : []), CODE] })}
${offline(home)}
</body>
</html>
`;

/** A demo by itself, for a frame on another page: docs/embed.md. demos/embed.js starts it as the address says. `at` is the way to the
 *  demos. It asks nothing of any other site, and search engines pass over it, because the demo's own page says the same and more. */
export const embed = (demo, at) => `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${safe(demo.title)} · QMKit</title>
<meta name="description" content="${safe(lineOf(demo))}">
<meta name="robots" content="noindex">
<link rel="stylesheet" href="${at}style.css">
${asked}
</head>
<body class="embed" data-demo="${demo.name}">
${failed(demo.title)}
<main></main>
<footer><a href="${at}${demo.name}/" target="_blank" rel="noopener">${safe(demo.title)}, in QMKit</a>${circle}</footer>
<noscript><p>${safe(demo.title)}: ${safe(lineOf(demo))} It is worked out in your browser, so it needs JavaScript.</p></noscript>
<script type="module" src="${at}embed.js" ${FAILED}></script>
</body>
</html>
`;

/** For a script that sends an address with a demo's name after # on to that demo's page. */
const follow = (to) => `const names = ${JSON.stringify(demos.map((d) => d.name))};
const name = location.hash.slice(1);`.concat(to);

/** The scenes for a headset, which are pages of their own: tools/build_xr.sh. Their part of the front page is like the demos' parts. */
export const XR = { kind: "webxr", heading: "WebXR Experience", words: "Stand inside a wavefunction and take hold of it, on Apple Vision Pro or another headset. Without one, each is an ordinary 3D view.", at: "xr/", scenes };

/** Every card there is: the demos, the pages beside them and the scenes. A scene may have the name of a demo, so the shared lists call it xr/bell. */
const everything = [...demos, ...PAGES, ...scenes];
const keyOf = (d) => (scenes.includes(d) ? `xr/${d.name}` : d.name);
/** `at` is the way to the demos, and `xr` the one to the scenes, where the site has them. */
const card = (d, demosAt, xr) => {
  if (scenes.includes(d) && xr === null) return "";
  const at = scenes.includes(d) ? xr : demosAt;
  const still = (end) => `<img src="${at}thumbs/${d.name}.${end}" width="1024" height="640" alt="" loading="lazy" decoding="async">`;
  const picture = scenes.includes(d) || recorded(d) ? `${still("webp")}<video src="${at}thumbs/${d.name}.mp4" width="1024" height="640" muted loop playsinline preload="none" tabindex="-1" aria-hidden="true"></video>` : still("svg");
  return `<a class="card" href="${at}${d.name}/"><span class="picture">${picture}</span>
<h3>${safe(d.title)}${scenes.includes(d) ? ' <span class="for">for a headset</span>' : ""}</h3><p>${safe(lineOf(d))}</p>${d.model ? `<p class="model"><b>Model:</b> ${safe(d.model)}</p>` : ""}</a>`;
};

/** What a page that is no lab has around it: the same bar as a lab, without a lab's tools, and at the bottom the labs that go with it and the other kits. `key` is its name in kit.json,
 *  `home`, `demosAt`, `xr` and `docs` are the ways to the grid, the demos, the scenes and the documentation. */
export const around = ({ key, home, demosAt, xr, docs }) => ({
  bar: bar({ kit: "QMKit", home, look: button, lab: false }),
  below: `${related({ kit: "QMKit", name: key, card: (name) => card(everything.find((d) => keyOf(d) === name), demosAt, xr) })}
${foot({ kit: "QMKit", links: [...(docs ? [[docs, "Documentation"]] : []), CODE] })}`,
});

/** The short film beside the name, 16 by 9: demos/thumbs/quantum-revolutions.mp4 and .webp, from examples/texcast/revolutions/. */
const FILM = {
  name: "quantum-revolutions",
  label: "Seven quantum revolutions in 30 seconds, without sound: a wave lands as dots, the states of an atom add up to a cat, looks at it find one dot each, pairs beat the local bound, ripples cross a field, a symmetry asks for the photon, and a cat is teleported back and forth.",
  live: { to: "revolutions/", words: "Play with it", at: true }, // tools/film_page.mjs. It goes on from the moment that the film is at
  more: { to: "https://github.com/TonyXTYan/QMKit/tree/main/examples/texcast/revolutions", words: "What it shows" },
};
/** The film with its links under it. Where only the grid is built, without the rest of the site, there is no live version to lead to. */
const filmed = (at, whole) => {
  const box = intro({ film: `${at}thumbs/${FILM.name}.mp4`, still: `${at}thumbs/${FILM.name}.webp`, label: FILM.label, more: whole ? FILM.live : FILM.more });
  return whole ? box.replace("</a></div>", `</a> <a href="${FILM.more.to}">${FILM.more.words}</a></div>`) : box; // intro() has room for one
};

/** When each was last changed, by the history of its own file. */
const dates = changes({ root: join(dirname(thumbs), ".."), files: Object.fromEntries([...demos.map(({ name }) => [name, [`demos/${name}.js`]]), ...PAGES.map(({ name }) => [name, [`demos/${name}`]]), ...scenes.map(({ name }) => [`xr/${name}`, [`xr/${name}.js`]])]) });
const shown = (all, xr) => [...all, ...(xr?.scenes ?? [])].map(keyOf);
/** The grid, in areas of physics, with a search and filters: tools/pages/. It runs no demo:
 *  its pictures are recordings from tools/thumbs.mjs, or a still where there is none yet. `at` is the way to the demos, `links` are LINKS, and `xr` is XR. */
export const grid = ({ at = "", links = [], all = [...demos, ...PAGES], xr = null } = {}) => `${head({
  title: "QMKit: quantum mechanics labs, live in your browser",
  up: at,
  description: abstract("QMKit", shown(all, xr).length),
  more: `${links.length ? '<link rel="alternate" type="text/markdown" href="llms.txt" title="The documentation as Markdown, for programs">\n' : ""}<script>
// Demos used to be tabs of one page, with addresses such as #hydrogen.
{
  ${follow(`\nif (names.includes(name)) location.replace(\`${at}\${name}/\`);`).replaceAll("\n", "\n  ")}
}
</script>
`,
})}<body>

<header class="top">
<h1>QMKit</h1>
<p>${abstract("QMKit", shown(all, xr).length)}</p>
${checks("QMKit")}
<button class="motion" type="button" hidden>Pause the pictures</button>
${filmed(at, links.length > 0)}
</header>

${finder({ kit: "QMKit", names: shown(all, xr), links, look: button, dates })}

<main>
${list({ kit: "QMKit", names: shown(all, xr), labels, card: (name) => card([...all, ...(xr?.scenes ?? [])].find((d) => keyOf(d) === name), at, xr?.at ?? null), dates })}
</main>

${listScript()}
${introScript()}
<script>
// A picture is fetched and plays only while it is on screen, over a still of itself that stays where a browser will not play it.
// Someone who asked for less motion, on their system or in the menu, gets the stills. The button is for everyone else, or to change that.
{
  const button = document.querySelector(".motion");
  const videos = document.querySelectorAll("main video");
  const seen = new Set();
  const less = () => document.documentElement.dataset.motion === "less"; // as the device says, or as the visitor chose in the menu
  let moving = !less();
  const follow = (video) => {
    if (moving && seen.has(video)) video.play().catch(() => {});
    else video.pause();
  };
  const show = () => { button.textContent = moving ? "Pause the pictures" : "Play the pictures"; };
  const watch = new IntersectionObserver((entries) => {
    for (const { target, isIntersecting } of entries) {
      seen[isIntersecting ? "add" : "delete"](target);
      follow(target);
    }
  }, { rootMargin: "80px" });
  for (const video of videos) {
    video.addEventListener("playing", () => video.classList.add("on"), { once: true });
    watch.observe(video);
  }
  const turn = () => {
    moving = !moving;
    videos.forEach(follow);
    show();
  };
  button.addEventListener("click", turn);
  addEventListener("physics-kits-motion", () => { if (less() && moving) turn(); });
  show();
  button.hidden = !videos.length;
}
</script>
${foot({ kit: "QMKit", links: [...links, CODE], keep: true })}
${offline()}
</body>
</html>
`;

/** What stays at an old address of the grid. From there, `to` is the way to the grid and `at` to the demos. A part of the grid, #games, stays with it. */
export const forward = (to, at = to) => `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>QMKit labs have moved</title>
<link rel="canonical" href="${to}">
<script>
${follow(`\nlocation.replace(names.includes(name) ? \`${at}\${name}/\` : "${to}" + location.search + location.hash);`)}
</script>
<noscript><meta http-equiv="refresh" content="0;url=${to}"></noscript>
</head>
<body><p>The labs are now <a href="${to}">in a grid</a>, each on its own page.</p></body>
</html>
`;

/** What stays where a page of the site was before: it goes on to `to`, with the settings that the address has after ? and #. location.replace() leaves no entry in the history, so Back leads to
 *  where the visitor came from. Its line about being kept offline names a file that is not there, on purpose: a worker of the site from before the move, which doesn't know of it, then leaves a
 *  lab that somebody kept as it is, and doesn't put this page in its place. The worker since then moves it: tools/moved.js. */
export const moved = (title, to) => `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${safe(title)} · QMKit labs</title>
<link rel="canonical" href="${to}">
<link rel="icon" href="data:,">
<meta name="offline" content="moved.js">
<script>location.replace("${to}" + location.search + location.hash);</script>
<noscript><meta http-equiv="refresh" content="0;url=${to}"></noscript>
<style>:root { color-scheme: light dark; } body { max-width: 60ch; margin: 15vh auto; padding: 0 20px; font: 17px/1.5 system-ui; }</style>
</head>
<body>
<h1>${safe(title)}</h1>
<p>This page has <a href="${to}">a new address</a>.</p>
</body>
</html>
`;

/** The way from one folder to another, as an address. */
const way = (from, to) => {
  const path = relative(resolve(from), resolve(to)).split(sep).join("/");
  return path && `${path}/`;
};

export function write(out, old, front, was) {
  const put = (file, text, folder = out) => {
    mkdirSync(dirname(join(folder, file)), { recursive: true });
    writeFileSync(join(folder, file), text);
  };
  const home = front ?? out;
  put("style.css", `${sheet(join(dirname(thumbs), "style.css"))}\n${shared()}`);
  put("sw.js", worker() + (was ? readFileSync(new URL("moved.js", import.meta.url), "utf8") : ""), home);
  const embeds = front ? join(front, "embed") : null;
  if (front) {
    put("index.html", grid({ at: way(front, out), links: LINKS, xr: XR }), front);
    put("index.html", forward(way(out, front), ""));
  } else {
    put("index.html", grid());
  }
  for (const demo of demos) {
    // What a page asks for once it runs: its demo, and where a graphics card may do the work, what drives that.
    const own = (at) => [`${demo.name}.js`, ...(demo.backends.includes("webgpu") ? ["qmkit-webgpu.js"] : [])].map((file) => at + file);
    const file = `${demo.name}/index.html`;
    put(file, ahead(page(demo, `../${way(out, home)}`, front && `../${way(out, front)}docs/`), join(out, demo.name), own("../")));
    put(`${demo.name}/explained/index.html`, explanation(demo, `../../${way(out, home)}`, front && `../../${way(out, front)}docs/`));
    if (embeds) {
      const at = `../${way(embeds, out)}`;
      put(file, ahead(embed(demo, at), join(embeds, demo.name), own(at)), embeds);
    }
    if (!recorded(demo)) {
      console.error(`${demo.name} has no moving thumbnail yet, so the grid shows a still: see tools/thumbs.mjs`);
      put(`thumbs/${demo.name}.svg`, still(demo, { theme: DEFAULT, width: 480, height: 300 }));
    }
  }
  for (const { name } of PAGES) {
    const text = readFileSync(join(dirname(thumbs), name, "index.html"), "utf8");
    const its = around({ key: name, home: `../${way(out, home)}`, demosAt: "../", xr: front ? "../../xr/" : null, docs: front && `../${way(out, front)}docs/` });
    put(`${name}/index.html`, text.replace("<!-- the look -->", `${dressed}\n${fonts()}`).replace("<!-- the bar -->", () => its.bar).replace("<!-- below it -->", () => its.below));
  }
  for (const folder of [old, was]) if (folder) put("index.html", forward(way(folder, home), way(folder, out)), folder);
  if (was) {
    const on = (path, title) => put(`${path}/index.html`, moved(title, way(join(was, path), join(out, path))), was);
    for (const { name, title } of [...demos, ...PAGES]) on(name, title);
    for (const { name, title } of demos) on(`${name}/explained`, `${title}, explained`);
    // The still pictures stay there too, for a front page from before that is open and asks for more of them as somebody scrolls, and for other sites.
    mkdirSync(join(was, "thumbs"), { recursive: true });
    for (const file of existsSync(thumbs) ? readdirSync(thumbs) : []) if (file.endsWith(".webp")) copyFileSync(join(thumbs, file), join(was, "thumbs", file));
  }
  fresh(out, front ? [join(front, "index.html"), ...demos.map(({ name }) => join(embeds, name, "index.html"))] : []);
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  if (!process.argv[2]) throw new Error("usage: node tools/pages.mjs OUT [FORWARD [FRONT [WAS]]]");
  write(...process.argv.slice(2, 6));
}
