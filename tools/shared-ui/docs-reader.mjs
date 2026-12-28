// Adapt the native Markdown/MathML compiler's chrome for the integrated site.
// Keep article HTML, code groups, Markdown, proof links and historical routes
// from tools/docs/build.mjs; do not generate a second set of explanations.
import { cpSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { pages, read, plain, mdOf } from "../docs/build.mjs";
import { UI } from "../shared-ui.mjs";
const source=fileURLToPath(new URL("./",import.meta.url));
const root=fileURLToPath(new URL("../../",import.meta.url));
const out=process.argv[2];
if(!out)throw new Error("usage: node tools/shared-ui/docs-reader.mjs DOCS");
const rev=execFileSync("git",["-C",root,"rev-parse","HEAD"],{encoding:"utf8"}).trim();
const sha=b=>createHash("sha256").update(b).digest("hex");
const pin=(text,prefix)=>text.replace(new RegExp(prefix+"https://github.com/TonyXTYan/QMKit/(blob|tree)/main/","g"),(_m,kind)=>prefix+"https://github.com/TonyXTYan/QMKit/"+kind+"/"+rev+"/");
const viewChoices=[["layout","Theme",[["native","Modern"],["plain","Academic"]]],["theme","Appearance",[["system","System"],["light","Light"],["dark","Dark"],["contrast","High contrast"]]],["size","Text size",["90","100","120","140","160"].map(v=>[v,v+"%"])],["motion","Motion preference",[["system","System"],["reduce","Reduce"],["full","Full"]]]];
const view=`<details class="kit-view" data-kit-view><summary>View</summary><div class="kit-view-body">${viewChoices.map(([name,title,items])=>`<fieldset><legend>${title}</legend>${items.map(([v,label])=>`<label><input type="radio" name="${name}" value="${v}"> ${label}</label>`).join("")}</fieldset>`).join("")}<button type="button" data-kit-view-done>Done</button></div></details>`;
const manifest=[],search=[];
for(const page of pages){
 const route=page.slug?page.slug+"/index.html":"index.html",up=page.slug?"../":"";
 const file=join(out,route),md=mdOf(page),original=readFileSync(file,"utf8"),markdown=readFileSync(join(out,md),"utf8");
 const mark=original.match(/style\.css(\?v=[a-f0-9]+)/)?.[1]||"";
 const ui=up+"../demo/"+UI;
 let html=original.replace(/<header>[\s\S]*?<\/header>/,`<nav class="kit-site-nav" aria-label="Kit navigation"><a href="${up}../" data-kit-destination="home" class="kit-nav-name">QMKit</a><a href="${up}../#catalogue" data-kit-destination="showcase">Simulations</a><a href="${up}../#library" data-kit-destination="home">Library</a><a href="${up||"./"}" data-kit-destination="docs" aria-current="page">Documentation</a><a href="https://github.com/TonyXTYan/QMKit">GitHub</a>${view}</nav>`);
 if(html===original)throw new Error("Unexpected native docs navigation: "+route);
 html=html.replace('<body>','<body data-kit-page="docs" class="qm-guide-index">')
   .replace(/<link rel="stylesheet" href="https:\/\/fonts.googleapis.com\/[^"]+">/,`<link rel="stylesheet" href="${ui}typography.css${mark}">`)
   .replace("</head>",`<link rel="stylesheet" href="${ui}site-nav.css${mark}"><link rel="stylesheet" href="${ui}reading.css${mark}"><link rel="stylesheet" href="${up}reading.css${mark}"><link rel="alternate" type="application/json" href="${up}agent-index.json" title="QMKit agent index"><script type="module" src="${up}reading.mjs"></script></head>`)
   .replace('if (to) location.replace("../" + to);','if (to) { const target=new URL("../"+to, location.href); target.search=location.search; location.replace(target); }');
 if(!page.slug)html=html.replace("</footer>",'<br><a href="agent-index.json" type="application/json">Agent index (JSON)</a></footer>');
 html=pin(html,'href="');
 const pinnedMd=markdown.replace(/\]\(https:\/\/github\.com\/TonyXTYan\/QMKit\/(blob|tree)\/main\//g,(_m,kind)=>`](https://github.com/TonyXTYan/QMKit/${kind}/${rev}/`);
 const sourceBytes=readFileSync(join(root,page.file)),committed=execFileSync("git",["-C",root,"show",rev+":"+page.file]);
 if(sha(sourceBytes)!==sha(committed))throw new Error("Documentation source differs from recorded revision: "+page.file);
 writeFileSync(file,html);writeFileSync(join(out,md),pinnedMd);
 const parsed=read(page);
 const headings=parsed.headings.filter(h=>h.id).map(h=>[h.id,plain(h.html)]);
 search.push([route,plain(parsed.title),headings]);
 manifest.push({source_path:page.file,source_sha256:sha(sourceBytes),source_url:`https://github.com/TonyXTYan/QMKit/blob/${rev}/${page.file}`,human_route:route,html_sha256:sha(html),compiler_html_sha256:sha(original),agent_route:md,agent_sha256:sha(pinnedMd),compiler_markdown_sha256:sha(markdown)});
}
for(const file of ["doc-search.mjs","doc-search.css","doc-math-overflow.mjs"])cpSync(join(source,file),join(out,file));
cpSync(join(source,"docs-reader.css"),join(out,"reading.css"));
writeFileSync(join(out,"doc-search-index.mjs"),"export const docSearchIndex="+JSON.stringify({QMKit:search})+";\n");
writeFileSync(join(out,"reading.mjs"),`import {refreshKitLinks} from "../demo/${UI}site-nav.mjs";
import {installDocMathOverflow} from "./doc-math-overflow.mjs";
import {installDocSearch} from "./doc-search.mjs";
const docs=new URL("./",import.meta.url),labs=new URL("../demo/",docs);
for(const a of document.querySelectorAll('.page a[href]:not([href^="#"])')){
 const u=new URL(a.href,location.href);if(u.origin!==docs.origin||!u.pathname.endsWith("/"))continue;
 if(u.pathname.startsWith(docs.pathname))a.dataset.kitDestination="docs";
 else if(u.pathname.startsWith(labs.pathname))a.dataset.kitDestination="lab";
}
refreshKitLinks();installDocMathOverflow();installDocSearch({kit:"QMKit",host:document.querySelector(".menu"),root:docs,refresh:refreshKitLinks});
`);
writeFileSync(join(out,"agent-index.json"),JSON.stringify({kit:"QMKit",revision:rev,routes_relative_to:"docs/",compiler:"tools/docs/build.mjs",pages:manifest},null,2)+"\n");
console.log("Native reader:", manifest.length,"HTML+Markdown pairs and",search.reduce((n,row)=>n+row[2].length,0),"heading links");
