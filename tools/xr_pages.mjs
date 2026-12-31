// Writes the pages of the WebXR scenes from xr/all.js: a page for each at OUT/<name>/index.html. tools/build_xr.sh runs it after copying
// the scripts. Their cards on the front page come from tools/pages.mjs.
//
//     node tools/xr_pages.mjs OUT

import { mkdirSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { scenes } from "../xr/all.js";
import { ahead } from "./ahead.mjs";
import { fresh } from "./fresh.mjs";
import { html } from "../demos/kit/tex.js";
import { button, dressed, fonts, sheet } from "./look.mjs";
import { FAILED, failed } from "./pages.mjs";

const safe = (text) => String(text).replace(/[&<>"]/g, (c) => `&#${c.charCodeAt(0)};`);

const page = (scene) => `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${safe(scene.title)} in WebXR · QMKit</title>
<meta name="description" content="${safe(scene.line)}">
${dressed}
${fonts()}
<link rel="stylesheet" href="../demo/style.css">
<link rel="stylesheet" href="../style.css">
</head>
<body data-scene="${scene.name}">

<div class="head">
<nav class="tabs" aria-label="WebXR experiences">
<a class="all" href="../../#webxr">QMKit</a>
${scenes.map((s) => `<a href="../${s.name}/"${s === scene ? ' aria-current="page"' : ""}>${safe(s.title)}</a>`).join("\n")}
</nav>
${button}
</div>

<main>
<section class="demo"></section>
${failed(scene.title)}
<section class="notes">
<h2>What is computed, and what is drawn</h2>
<div class="columns">
${scene.notes.map(([title, text]) => `<div><h3>${html(title)}</h3><p>${html(text)}</p></div>`).join("\n")}
</div>
</section>
</main>
<noscript><p class="top">${safe(scene.title)}: ${safe(scene.line)} It is worked out in your browser, so it needs JavaScript.</p></noscript>

<script type="module" src="../main.js" ${FAILED}></script>
</body>
</html>
`;

const out = process.argv[2];
if (!out) throw new Error("usage: node tools/xr_pages.mjs OUT");
mkdirSync(join(out, "demo"), { recursive: true });
writeFileSync(join(out, "demo/style.css"), sheet(fileURLToPath(new URL("../demos/style.css", import.meta.url))));
for (const scene of scenes) {
  mkdirSync(join(out, scene.name), { recursive: true });
  writeFileSync(join(out, scene.name, "index.html"), ahead(page(scene), join(out, scene.name), [`../${scene.name}.js`]));
}
fresh(out);
