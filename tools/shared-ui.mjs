// Presentation adapter for the native QMKit Pages builder. This file only
// generates markup and copies audited presentation modules; models, embeds and
// the native fallback remain the output of the ordinary source generators.
import { cpSync, existsSync, mkdirSync, readFileSync, readdirSync, statSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { createHash } from "node:crypto";
import { fileURLToPath } from "node:url";
import { guideOf } from "./guides.mjs";

const root = fileURLToPath(new URL("../", import.meta.url));
const source = join(root, "tools/shared-ui");
const vendor = join(source, "vendor");
const registry = JSON.parse(readFileSync(join(source, "registry.json"), "utf8"));
const related = JSON.parse(readFileSync(join(source,"related.json"), "utf8"));
const safe = (value) => String(value).replace(/[&<>"]/g, c => `&#${c.charCodeAt(0)};`);
const squash = text => text.replace(/\s+/g, " ").trim();
const digest=bytes=>createHash("sha256").update(bytes).digest("hex");
export function verifySharedCore() {
  const lock=JSON.parse(readFileSync(join(root,"labs-shared.lock"),"utf8"));
  const bytes=readFileSync(join(source,"core-manifest.json"));
  if(lock.repo!=="TonyXTYan/TonyXTYan.github.io" || lock.path!=="shared-ui/v1" || !/^[0-9a-f]{40}$/.test(lock.commit) || lock.manifest_sha256!==digest(bytes))throw new Error("Shared presentation core lock does not match the local manifest.");
  const manifest=JSON.parse(bytes);
  for(const [file,expected] of Object.entries(manifest.files)) {
    if(!/^[a-z0-9.-]+$/.test(file)||digest(readFileSync(join(vendor,file)))!==expected)throw new Error("Shared presentation core byte mismatch: "+file);
  }
  return lock.commit;
}
const sha = createHash("sha256");
for (const path of readdirSync(vendor, { recursive: true }).map(String).sort()) {
  const file = join(vendor, path);
  if (existsSync(file) && statSync(file).isFile()) sha.update(path).update("\0").update(readFileSync(file)).update("\0");
}
export const UI = `shared-ui/${sha.digest("hex").slice(0, 12)}/`;
const put = (file, text) => { mkdirSync(resolve(file, ".."), { recursive: true }); writeFileSync(file, text); };
export const sharedLab = name => registry[name]?.workbench === true;
const selections = (name, legend, choices) => `<fieldset id="${name}"><legend>${legend}</legend><div class="lab-view-choices">${choices.map(([key,label])=>`<label><input type="radio" name="${name}" value="${key}"> ${label}</label>`).join("")}</div></fieldset>`;
const choices = { layout:[["workbench","Modern"],["plain","Academic"]], theme:[["system","System"],["light","Light"],["dark","Dark"],["contrast","High contrast"]] };
const wear = mode => `<script>{
 const q=new URLSearchParams(location.search),r=document.documentElement;
 let k="native",t="system";try{k=localStorage.getItem("physics-ui-layout")||k;t=localStorage.getItem("physics-ui-theme")||t}catch{}
 if(["native","plain","workbench"].includes(q.get("layout")))k=q.get("layout");
 if(["system","light","dark","contrast"].includes(q.get("theme")))t=q.get("theme");
 r.dataset.layout=k==="plain"?"plain":"${mode}";r.dataset.theme=t==="system"?(matchMedia("(prefers-color-scheme: dark)").matches?"dark":"light"):t==="light"?"light":"dark";
 r.dataset.contrast=String(t==="contrast");r.dataset.previewFont="default";
}</script>`;
const sheet = (path,mark) => `<link rel="stylesheet" href="${path}${mark}">`;
const module = path=>`<script type="module" src="${path}"></script>`;
const heading = ({title,description,head}) => `<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>${safe(title)}</title><meta name="description" content="${safe(description)}">${head}</head>`;
const compactHeader = (name,home,docs) => `<nav class="kit-site-nav" aria-label="${name} navigation"><a class="kit-nav-name" href="${home}" data-kit-destination="home">QMKit</a><a href="${home}#catalogue" data-kit-destination="showcase">Simulations</a><a href="${docs}" data-kit-destination="docs">Documentation</a><a href="https://github.com/TonyXTYan/QMKit">GitHub</a></nav>`;
const footer = base => `<footer class="compact-footer unified-kit-links"><a href="${base}" data-kit-destination="home">QMKit home</a><a href="${base}docs/" data-kit-destination="docs">Documentation</a><a href="https://github.com/TonyXTYan/QMKit">Source on GitHub</a><a href="https://github.com/TonyXTYan/QMKit/issues">Issues and corrections</a></footer>`;

export function evidenceOf(name) {
  const e = registry[name]?.example, guide = guideOf(name);
  if (!e) return null;
  const lines = readFileSync(join(root, e.path), "utf8").split(/\r?\n/);
  // If another branch moved or changed source at the specified lines,
  // omit the example rather than attach stale evidence to a new run.
  if (!squash(lines.slice(e.start - 1, e.end).join(" ")).includes(squash(e.text))) return null;
  return { code:e.text, source:`https://github.com/TonyXTYan/QMKit/blob/${e.revision}/${e.path}#L${e.start}${e.end===e.start?"":"-L"+e.end}`,
    guide: guide ? `docs/${guide.to}` : "docs/", near: guide?.near ?? true };
}
export const exampleAttributes = (name,base) => {
  const e=evidenceOf(name);
  const guide=e?.guide || "docs/";
  return (e?` data-example-language="JavaScript" data-example-source="${safe(e.source)}" data-example="${safe(e.code)}"`:"")
    + ` data-example-doc="${safe(base+guide)}" data-kit-destination="lab"`;
};
export const exampleBlock = (name) => {
  const e=evidenceOf(name); if(!e)return "";
  return `<div class="unified-code"><div class="unified-code-block"><pre aria-label="JavaScript code excerpt"><code>${safe(e.code)}</code></pre><div class="unified-code-links"><a aria-label="Source line" data-code-action="source" href="${safe(e.source)}">Source</a><a aria-label="${e.near?"Related documentation":"Model and evidence"}" data-kit-destination="docs" href="${safe(e.guide)}">Documentation</a></div></div></div>`;
};

export function sharedPage({demo,title,description,original,all,home,docs,mark}) {
  const data=registry[demo.name];
  const attrs={ "data-rendering-roles":JSON.stringify(data.rendering||{}),
    ...(data.solvers!==undefined?{"data-solver-keys":JSON.stringify(data.solvers)}:{}),
    ...(data.note?{"data-settings-note":data.note}:{}) };
  const raw=original.match(/<main id="demo" tabindex="-1">([\s\S]*?)<\/main>/)?.[1];
  const noscript=original.match(/<noscript>[\s\S]*?<\/noscript>/)?.[0];
  if (!raw?.includes('<section class="demo"></section>') || !noscript) throw new Error("Native lab markup has changed: "+demo.name);
  const preload = [...original.matchAll(/<link rel="modulepreload" href="[^"]+">/g)].map(m=>m[0]).filter(s=>!s.includes("/main.js?")).join("\n");
  const ui="../"+UI;
  const options=all.map(d=>`<option value="${safe(d.name)}"${demo===d?' selected':''}>${safe(d.title)}</option>`).join("");
  const top=`<header class="head"><div class="preview-debug-bar" aria-label="Debug controls" hidden></div><div class="lab-toolbar"><nav class="pilot-nav kit-site-nav" aria-label="Lab navigation">
<a class="kit-nav-name" href="${home}" data-kit-destination="home">QMKit</a><a id="pilotHome" href="${home}#catalogue" data-kit-destination="showcase">Simulations</a>${docs?`<a href="${docs}" data-kit-destination="docs">Documentation</a>`:""}<a href="https://github.com/TonyXTYan/QMKit">GitHub</a><label>Lab <select id="pilotLab" aria-label="Lab">${options}</select></label></nav></div></header>`;
  const intro=`<div class="pilot-intro"><h1>${safe(demo.title)}</h1><p class="lead">${safe(description)}</p><div class="figure-toolbar"><div class="lab-actions"><details class="pilot-options lab-view-options"><summary>View</summary><div class="lab-view-panel">${selections("pilotLayout","Theme",choices.layout)}${selections("pilotTheme","Appearance",choices.theme)}<button id="closeLabView" type="button">Done</button></div></details></div></div></div>`;
  const main=raw.replace('<section class="demo"></section>', '<p class="pilot-loading" role="status">Loading the simulator…</p><section class="demo"></section>').replace(/<a href="([^"]*docs\/[^"]*)">/g,'<a href="$1" data-kit-destination="docs">');
  const map=new Map(all.map(d=>[d.name,d.title]));
  const links=(related[demo.name]||[]).filter(name=>map.has(name)&&name!==demo.name).map(name=>`<li><a href="../${safe(name)}/" data-kit-destination="lab">${safe(map.get(name))}</a></li>`);
  const relatedNav=links.length?`<nav class="related-labs" aria-label="Related labs"><h2>Related labs</h2><ul>${links.join("")}</ul></nav>`:"";
  return heading({title,description,head:wear("workbench")+sheet("../style.css",mark)+["themes.css","density.css","typography.css","site-nav.css","native-toolbars.css","related-labs.css"].map(file=>sheet(ui+file,mark)).join("")+preload})+
    `<body class="pilot" data-demo="${safe(demo.name)}" data-kit-page="lab" data-kit="QMKit" data-native-version="${mark}" ${Object.entries(attrs).map(([k,v])=>k+'="'+safe(v)+'"').join(" ")}><a class="skip" href="#demo">Skip to the lab</a>${top}${intro}
<main id="demo" tabindex="-1">${main}<p class="use"><a href="original.html">Original native layout</a> · <a href="${home}#catalogue" data-kit-destination="showcase">All labs</a></p></main>${noscript}${relatedNav}${module(ui+"pilot.mjs")}${module(ui+"site-nav.mjs")}</body></html>`;
}
export function sharedGrid({demos,groups,xr,card,at,mark}) {
  const ui=at+UI,choices=`<div class="shared-ui-choices"><label>Theme <select id="catalogueLayout"><option value="native">Modern</option><option value="plain">Academic</option></select></label><label>Appearance <select id="catalogueTheme"><option value="system">System</option><option value="light">Light</option><option value="dark">Dark</option><option value="contrast">High contrast</option></select></label></div>`;
  const state=`<script>{const u=new URL(location.href),q=u.searchParams;if(["system","reduce","full"].includes(q.get("motion"))){if(!q.has("readingMotion"))q.set("readingMotion",q.get("motion"));q.delete("motion")}let saved={};try{saved=JSON.parse(localStorage.getItem("physics-ui-browse-QMKit")||"{}")||{}}catch{}if(!q.has("view")&&!["grid","list"].includes(saved.view))q.set("view","list");if(!q.has("density")&&!["compact","normal","spacious"].includes(saved.density))q.set("density","compact");if(u.href!==location.href)history.replaceState(history.state,"",u)}</script>`;
  const shell=heading({title:"QMKit · Quantum mechanics labs and library",description:`Quantum mechanics solved live in your browser in ${demos.length} native labs.`,head: wear("native")+state+["front.css","typography.css","catalogue.css","site-nav.css","compact-home.css","qm-native.css","reading.css","showcase-info.css","unified-kit.css","unified-home-actions.css","unified-footer.css"].map(file=>sheet(ui+file,mark)).join("")+'<link rel="alternate" type="text/markdown" href="llms.txt" title="Documentation as Markdown">'});
  const rows=groups.map(([kind,label,words,items])=>`<section id="${safe(kind)}"><h2>${safe(label)}</h2><p>${safe(words)}</p><ul class="labs">${items.map(d=>card(d,at,true)).join("\n")}</ul></section>`).join("\n");
  const xrRows=`<section id="${xr.kind}"><h2>${safe(xr.heading)}</h2><p>${safe(xr.words)}</p><ul class="labs">${xr.scenes.map(d=>card(d,xr.at,true)).join("\n")}</ul></section>`;
  return shell+`<body class="catalogue-page kit-home kit-home-v45 kit-home-v47 kit-unified" data-kit-page="showcase" data-kit-unified="QMKit"><header class="site-header"><a class="site-skip" href="#content">Skip to content</a>${compactHeader("QMKit","./","docs/")}</header>
<main id="content" class="compact-home-content"><header class="compact-intro"><div class="compact-intro-copy"><h1>QMKit</h1><p>Quantum mechanics in ${demos.length} native labs, solved in your browser, plus a benchmark and WebXR experiences.</p></div></header><section aria-labelledby="labs-title" id="labs" class="unified-catalogue"><h2 id="labs-title">Simulations</h2><p>Explore the source-backed labs and their documented models. <button class="motion" type="button" hidden>Pause the pictures</button></p><div id="catalogue"></div>${choices}${rows}${xrRows}</section><section id="library" aria-labelledby="library-title"><h2 id="library-title">Library</h2><p>QMKit provides working quantum mechanics routines in JavaScript, Python, Rust, Julia and Wolfram. Explore the public API and its documented conventions.</p><ul><li><a class="link" href="docs/">Documentation</a></li><li><a href="docs/start/">Getting started</a></li><li><a href="https://github.com/TonyXTYan/QMKit/blob/main/spec/api.md">API specification</a></li><li><a href="${at}gpu/">CPU and GPU benchmark</a></li></ul></section>${footer("")}</main>
${module(ui+"catalogue-v50.mjs")}${module(ui+"site-nav.mjs")}${module(ui+"preview.mjs")}${module(ui+"unified-kit.mjs")}</body></html>`;
}
const redirect = (anchor, base="../") => `<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><title>QMKit · ${safe(anchor)}</title><link rel="canonical" href="${base}#${anchor}"><script>{const u=new URL("${base}",location.href);u.search=location.search;u.hash=location.hash||"#${anchor}";location.replace(u.href)}</script></head><body><a href="${base}#${anchor}">Continue to QMKit</a></body></html>`;
export function installSharedUi({out,front,mark,demos,groups,xr,card,lineOf,home,docs}) {
  // Copy only source-owned presentation code under a content-addressed path.
  // The native build was already marked: do not change any engine/cache URL.
  verifySharedCore();
  cpSync(vendor,join(out,UI),{recursive:true});
  const grid=join(front,"index.html");
  put(join(front,"original-gallery.html"),readFileSync(grid));
  put(grid,sharedGrid({demos,groups,xr,card,at:home,mark}));
  for(const demo of demos) {
    if(!sharedLab(demo.name))continue;
    const file=join(out,demo.name,"index.html"),original=readFileSync(file,"utf8");
    put(join(out,demo.name,"original.html"),original);
    put(file,sharedPage({demo,title:`${demo.title} · QMKit labs`,description:lineOf(demo),original,all:demos,home:"../../",docs:"../../docs/",mark}));
  }
  put(join(front,"showcase/index.html"),redirect("catalogue"));put(join(front,"library/index.html"),redirect("library"));
}
