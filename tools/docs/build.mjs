// Writes the documentation from the Markdown in docs/ and spec/ and two READMEs, one page for each file named in CONTENTS. tools/build_docs.sh runs it.
//
//     node tools/docs/build.mjs OUT
//
// The Markdown stays plain enough to read on GitHub. What is done to it here:
// - $…$, $`…`$ and blocks marked `math` hold LaTeX, which becomes MathML, so a page needs no script or font of its own to show it. GitHub
//   shows the same three, but takes backslashes such as that of \, out of $…$ and $$…$$ before it reads them: see `trouble`
// - a link to another page's file leads to that page, a link to any other file of the repository to GitHub, and a full address on
//   the site becomes a relative one. A link to nothing stops the build
// - blocks of code in different languages that follow each other directly become tabs
// - under a block marked `js live` the page runs that very code, on an element called `element`, and under one marked `html live` it has
//   that very HTML, with what it asks of the site taken from the same build
// - docs/settings.md is filled in with the settings of every demo, from tools/docs/settings.mjs
//
// For programs that read, such as AI agents, the same Markdown goes beside each page, start.md beside start/, with links that lead to the Markdown of
// the other pages. OUT/llms.txt lists it all, from CONTENTS (https://llmstxt.org).

import { cpSync, existsSync, mkdirSync, readFileSync, readdirSync, statSync, writeFileSync } from "node:fs";
import { dirname, join, relative, resolve, sep } from "node:path";
import { fileURLToPath } from "node:url";
import { fresh } from "../fresh.mjs";
import { button, dressed, fonts, printed } from "../look.mjs";
import { media } from "../media.mjs";
import { docBar, docsCss, docsScript } from "../pages/docs.mjs";
import { dress, foot } from "../pages/parts.mjs";
import { Marked } from "marked";
import temml from "temml";
import { LIST, list } from "./settings.mjs";

export const root = fileURLToPath(new URL("../..", import.meta.url));
const SITE = "https://tonyxtyan.github.io/QMKit/";
const REPO = "https://github.com/TonyXTYan/QMKit";

/** The pages in reading order, in groups: `[address, file, short title]`. A new page needs a line here and nothing else. */
export const CONTENTS = [
  ["Start", [
    ["", "docs/index.md", "Overview"],
    ["start", "docs/start.md", "Getting started"],
  ]],
  ["Guide", [
    ["grids", "docs/grids.md", "Grids and transforms"],
    ["evolution", "docs/evolution.md", "Evolving a wave"],
    ["states", "docs/states.md", "States and scattering"],
    ["units", "docs/units.md", "Units, errors, conventions"],
  ]],
  ["Physics", [
    ["interference", "docs/interference.md", "Interference and entanglement"],
    ["atoms", "docs/atoms.md", "Atoms and spins"],
    ["computing", "docs/computing.md", "Quantum information"],
    ["small-systems", "docs/small-systems.md", "Small systems"],
    ["perturbation", "docs/perturbation.md", "Perturbation theory"],
    ["quanta", "docs/quanta.md", "Counting quanta"],
    ["feedback", "docs/feedback.md", "Measurement and feedback"],
    ["measurement", "docs/measurement.md", "Quantum measurement"],
    ["gauge", "docs/gauge.md", "Gauge theories"],
    ["universe", "docs/universe.md", "Your own universe"],
    ["galaxy", "docs/galaxy.md", "How a galaxy turns"],
    ["noether", "docs/noether.md", "Noether's theorem"],
    ["symmetry", "docs/symmetry.md", "Symmetry and forces"],
  ]],
  ["Labs", [
    ["embed", "docs/embed.md", "In your own page or slides"],
    ["settings", "docs/settings.md", "Every lab's settings"],
    ["demos", "docs/demos.md", "Using and writing labs"],
  ]],
  ["Single labs", [
    ["slab-sound", "docs/slab-sound.md", "Sound in a flat condensate"],
    ["quantum-fluid", "docs/quantum-fluid.md", "A quantum fluid"],
    ["quantum-field", "docs/quantum-field.md", "A quantum field"],
    ["interpretations", "docs/interpretations.md", "Four stories of one slit"],
    ["collapse", "docs/collapse.md", "Quantum or collapse"],
    ["decoherence", "docs/decoherence.md", "Three ways to decohere"],
    ["polarisers", "docs/polarisers.md", "Three polarisers"],
    ["spdc", "docs/spdc.md", "Photon pairs from a crystal"],
    ["epr", "docs/epr.md", "The EPR argument of 1935"],
    ["fermi-sea", "docs/fermi-sea.md", "Fermi sea and mixtures"],
    ["laser-cooling", "docs/laser-cooling.md", "Laser cooling"],
    ["quantum-pool", "docs/quantum-pool.md", "Quantum pool"],
    ["gate-noughts", "docs/gate-noughts.md", "Noughts and gates"],
    ["laser", "docs/laser.md", "Build a laser"],
    ["laser-amplifier", "docs/laser-amplifier.md", "Amplify light"],
    ["gravity-entanglement", "docs/gravity-entanglement.md", "Entangled by gravity"],
    ["fourier-flight", "docs/fourier-flight.md", "Fourier flight"],
    ["stirap-courier", "docs/stirap-courier.md", "Quantum Courier"],
    ["topological-conveyor", "docs/topological-conveyor.md", "Topological conveyor"],
    ["hofstadter", "docs/hofstadter.md", "Hofstadter butterfly"],
    ["standard-model", "docs/standard-model.md", "Standard Model diagrams"],
  ]],
  ["Reference", [
    ["api", "spec/api.md", "API"],
    ["conventions", "spec/conventions.md", "Conventions"],
    ["tracks", "docs/tracks.md", "Implementations"],
    ["julia", "julia/README.md", "Julia"],
    ["wolfram", "wolfram/README.md", "Wolfram Language"],
    ["accuracy", "docs/accuracy.md", "Accuracy and tests"],
    ["proofs", "docs/proofs.md", "Proofs in Lean"],
  ]],
];
/** Headings that went to another page or got another name, by the page they were on: a link to the old place leads to the new one. */
export const MOVED = {
  demos: { "what-works-a-demo-out": "demos/#what-works-a-lab-out", "writing-a-demo": "demos/#writing-a-lab" },
  "quantum-fluid": { "the-demo": "quantum-fluid/#the-lab", "what-works-the-demo-out": "quantum-fluid/#what-works-this-lab-out" },
  "small-systems": { "counting-quanta": "quanta/#light-in-a-mode", "an-atom-in-a-cavity": "quanta/#an-atom-in-a-cavity", "atoms-on-a-few-sites": "quanta/#atoms-on-a-few-sites" },
};
export const pages = CONTENTS.flatMap(([group, its]) => its.map(([slug, file, short]) => ({ group, slug, file, short })));

const safe = (text) => String(text).replace(/[&<>"]/g, (c) => `&#${c.charCodeAt(0)};`);
export const plain = (html) => html.replace(/<annotation[\s\S]*?<\/annotation>|<[^>]*>/g, "").replace(/&#(\d+);/g, (_, n) => String.fromCharCode(n))
  .replace(/&lt;/g, "<").replace(/&gt;/g, ">").replace(/&quot;/g, '"').replace(/&amp;/g, "&");
/** The name GitHub gives a heading, so that a link with # works there and here. */
export const anchor = (text) => text.toLowerCase().replace(/[^\p{L}\p{N}\s_-]/gu, "").trim().replace(/\s/g, "-");

/** A sign that is a whole raised or lowered part, such as a dagger, stands without the space it would have between two terms. */
const maths = (tex, display) => temml.renderToString(tex, { displayMode: display, throwOnError: true, strict: true })
  .replace(/<mo(?![^>]*lspace)([^>]*>[^<]*<\/mo><\/m(?:sub|sup|subsup)>)/g, '<mo lspace="0em" rspace="0em"$1');
const INLINE = /^\$(?! )(?:`([^`\n]+)`|((?:\\.|[^$\\\n`])+?))(?<! )\$(?!\d)/;
/** What GitHub would show wrongly of the LaTeX in a page's source, in words, one for each place. All of this was seen there:
 *  - its Markdown goes over $…$ and $$…$$ first. It takes the backslash from \, \{ \_ and their like and one from \\, so x\,dx comes out as x,dx, and
 *    reads _ after a bracket, or two *, as the marks of slanted words. It leaves $`…`$ and blocks of `math` alone
 *  - it sees no formula where a letter or a digit touches a dollar from outside, nor in $…$ that ends in a bracket with another behind it
 *  - it leaves the letters to the browser, and Chrome draws \mathcal L as a plain L. The letter ℒ itself stays what it is
 *  - in a block of `math` a line that ends in \\ gets a third backslash, and such a block inside a list stays code. There a $`\displaystyle …`$ that is
 *    a paragraph of its own does the same, and here it is set as a block is */
export function trouble(source) {
  const found = [];
  const words = source.replace(/^( *)(`{3,})([^\n]*)\n([\s\S]*?)^\1\2 *$/gm, (_, indent, ticks, lang, text) => {
    if (lang === "math" && indent) found.push("write a displayed formula in a list as a paragraph that is only $`\\displaystyle …`$");
    if (lang === "math" && /\\\\ *$/m.test(text)) found.push("put \\\\ at the start of the next line and not at the end of this one");
    return "";
  });
  if (/\$[^$\n]*\\mathcal\b|^```math\n[^`]*\\mathcal\b/m.test(source)) found.push("write the script letter itself, such as ℒ, and not \\mathcal L");
  if (/^ *\$\$/m.test(words)) found.push("write a displayed formula as a block of code marked `math`, not between $$");
  const letter = /[\p{L}\p{N}]/u;
  for (let i = 0; i < words.length; i++) {
    const [code] = (words[i] === "`" && /^(`+)(?!`)[\s\S]*?[^`]\1(?!`)/.exec(words.slice(i))) || (words[i] === "$" && INLINE.exec(words.slice(i))) || [];
    if (!code) continue;
    const [before, after] = [words[i - 1] ?? "", words[i + code.length] ?? ""];
    if (code[0] === "$" && (letter.test(before) || letter.test(after))) found.push(`a letter touches ${code}`);
    else if (code[0] === "$" && code[1] !== "`" && (/\\[^A-Za-z0-9\s]|[^\p{L}\p{N}\s\\]_|\*.*\*/u.test(code) || (code.endsWith(")$") && after === ")"))) found.push(`write ${code} as $\`${code.slice(1, -1)}\`$`);
    i += code.length - 1;
  }
  return found.map((what) => `${what}, or GitHub shows it wrongly`);
}
const LANGUAGES = { python: "Python", js: "JavaScript", rust: "Rust", julia: "Julia", wl: "Wolfram", sh: "Shell", html: "HTML", latex: "LaTeX", toml: "TOML" };
/** Code with its comments set back. `#` starts one in Python, Julia, shell and TOML, `//` in JavaScript and Rust, `%` in LaTeX and `(*` in
 *  the Wolfram Language, where it ends with the line in these pages. */
function code(text, lang) {
  const mark = { python: "#", sh: "#", toml: "#", julia: "#", js: "//", rust: "//", latex: "%", wl: "(*" }[lang];
  if (!mark) return safe(text);
  return text.split("\n").map((line) => {
    let quote = "";
    for (let i = 0; i < line.length; i++) {
      const c = line[i];
      if (quote) {
        if (c === "\\") i++;
        else if (c === quote) quote = "";
      } else if (lang !== "latex" && (c === '"' || (c === "`" && lang !== "wl") || (c === "'" && !["rust", "julia", "wl"].includes(lang)))) quote = c;
      else if (line.startsWith(mark, i) && (i === 0 || line[i - 1] === " ")) return `${safe(line.slice(0, i))}<i>${safe(line.slice(i))}</i>`;
    }
    return safe(line);
  }).join("\n");
}

/** The Markdown of a page, with what the build fills in. */
const sourceOf = (page) => readFileSync(join(root, page.file), "utf8").replace(LIST, () => list());
/** The file of the repository that a link in `from` leads to, and the page it is, if it is one. */
function behind(from, href) {
  const [path, hash = ""] = href.split("#");
  const file = relative(root, resolve(root, dirname(from), path)).split(sep).join("/");
  if (file.startsWith("..") || !existsSync(join(root, file))) throw new Error(`${from}: there is no ${file}`);
  return { file, hash: hash && `#${hash}`, page: pages.find((p) => p.file === file) };
}
const onGitHub = (file) => `${REPO}/${statSync(join(root, file)).isDirectory() ? "tree" : "blob"}/main/${file}`;

/** Where the Markdown of a page lies beside the pages. */
export const mdOf = (page) => `${page.slug || "index"}.md`;
/** A page's Markdown for that place: the source as it is, but for the links, which lead to the other pages' Markdown, to GitHub, or to the pictures there. */
export function markdown(page) {
  const lead = (href) => {
    if (/^(#|https:)/.test(href)) return href;
    const { file, hash, page: to } = behind(page.file, href);
    if (file.startsWith("docs/figures/")) return file.slice("docs/".length);
    return (to ? mdOf(to) : onGitHub(file)) + hash;
  };
  // A block or a span of code is taken whole and left alone, so that only links are changed, also those whose words are code.
  return sourceOf(page).replace(/^ *(`{3,})[\s\S]*?^ *\1 *$|(`+)(?!`)[^\n]*?[^`\n]\2(?!`)|\]\(([^()\s]+)\)/gm, (it, _block, _span, href) => (href ? `](${lead(href)})` : it));
}

/** The list for programs that read: what there is, in the order of CONTENTS, with the first sentence and the parts of each page. `all` are the pages as `read` gives them. */
export const llms = (all) => `# QMKit

> Quantum mechanics for teaching and simulation: grids and transforms, wavepacket evolution in one and two dimensions, the textbook systems in closed form, small open systems, and a gallery of labs that run live in the browser. The same API in Python, JavaScript, Rust, Julia and the Wolfram Language.

- Version 0.1.0. Nothing is on PyPI, npm or crates.io: [Getting started](${SITE}docs/start.md) says how to install it from the repository
- Names are those of the [API](${SITE}docs/api.md), snake_case in Python and Julia, camelCase in JavaScript, and one symbol such as WellsInfinite in the Wolfram Language
- Every constructor takes m and hbar, both 1 unless you say otherwise. [Conventions](${SITE}docs/conventions.md) fixes signs, factors and geometry
- Each page below is Markdown with LaTeX. The same address with a slash in place of .md, such as ${SITE}docs/start/, is the page for people

${CONTENTS.map(([group, its]) => `## ${group}\n\n${its.map(([slug]) => {
  const page = all.find((p) => p.slug === slug);
  const parts = page.headings.filter((h) => h.depth === 2).map((h) => plain(h.html));
  return `- [${plain(page.title)}](${SITE}docs/${mdOf(page)}): ${page.about.replace(/\s+/g, " ")}${parts.length > 1 && parts.length < 15 ? ` Its parts: ${parts.join("; ")}` : ""}`;
}).join("\n")}`).join("\n\n")}

## Optional

- [The labs](${SITE}): the gallery itself, one page for each lab at demo/NAME/
- [The code](${REPO}), with [AGENTS.md](${REPO}/blob/main/AGENTS.md) for whoever changes it
`;

/** Reads one page: its HTML, title, first paragraph, headings, and the links to look at once all pages are read. */
export function read(page) {
  const source = sourceOf(page);
  const headings = [];
  const links = [];
  const taken = new Map();
  let count = 0;
  const fail = (what) => { throw new Error(`${page.file}: ${what}`); };
  for (const what of trouble(source)) fail(what);
  const up = page.slug ? "../" : "";

  function address(href) {
    if (href.startsWith("#")) {
      links.push([page.slug, href.slice(1)]);
      return href;
    }
    if (href.startsWith(SITE)) {
      const to = href.slice(SITE.length);
      const demo = /^demo\/([\w-]+)\/$/.exec(to)?.[1];
      if (demo && !existsSync(join(root, "demos", `${demo}.js`)) && !demoNames().includes(demo)) fail(`there is no lab at ${href}`);
      if (to.startsWith("docs/")) fail(`link to the file and not to ${href}`);
      return `${up}../${to}`;
    }
    if (/^https:\/\//.test(href)) return href;
    if (/^[a-z]+:/.test(href)) fail(`what is ${href}?`);
    const { file, hash, page: to } = behind(page.file, href);
    if (!to) return onGitHub(file) + hash;
    links.push([to.slug, hash.slice(1)]);
    return `${up}${to.slug ? `${to.slug}/` : up ? "" : "./"}${hash}`;
  }

  const md = new Marked({
    extensions: [
      {
        name: "formula", level: "block",
        tokenizer(s) {
          const m = /^\$`([^`\n]+)`\$ *(?:\n{2,}|\n?$)/.exec(s);
          return m && { type: "formula", raw: m[0], text: m[1] };
        },
        renderer: (t) => `<div class="maths">${maths(t.text, true)}</div>\n`,
      },
      {
        name: "maths", level: "inline",
        start: (s) => s.indexOf("$"),
        tokenizer(s) {
          const m = INLINE.exec(s);
          return m && { type: "maths", raw: m[0], text: m[1] ?? m[2] };
        },
        renderer: (t) => maths(t.text, false),
      },
    ],
    renderer: {
      heading({ tokens, depth }) {
        const html = this.parser.parseInline(tokens);
        if (depth === 1) {
          headings.push({ depth, html });
          return "";
        }
        const name = anchor(plain(html));
        const n = taken.get(name) ?? 0;
        taken.set(name, n + 1);
        const id = n ? `${name}-${n}` : name;
        headings.push({ depth, id, html });
        return `<h${depth} id="${safe(id)}"><a href="#${safe(id)}">${html}</a></h${depth}>\n`;
      },
      link({ href, title, tokens }) {
        return `<a href="${safe(address(href))}"${title ? ` title="${safe(title)}"` : ""}>${this.parser.parseInline(tokens)}</a>`;
      },
      image({ href, text }) {
        const file = join(dirname(page.file), href);
        if (!text) fail(`${href} needs words for those who cannot see it`);
        if (!existsSync(join(root, file))) fail(`there is no ${file}`);
        const drawn = readFileSync(join(root, file), "utf8").trim();
        if (!/^<svg [^>]*viewBox="0 0 \d+ \d+"/.test(drawn)) fail(`${href} is no SVG with a viewBox`);
        return drawn.replace("<svg ", `<svg class="drawn" role="img" aria-label="${safe(text)}" `); // in the page itself, so that it takes the page's colours
      },
      code({ text, lang = "" }) {
        if (lang === "math") return `<div class="maths">${maths(text, true)}</div>\n`;
        const [name, live] = lang.split(" ");
        const block = `<pre data-lang="${LANGUAGES[name] ?? ""}"><code>${code(text, name)}</code></pre>\n`;
        if (live !== "live") return block;
        if (name === "html") return `${block}<div class="live html">${text.replaceAll(SITE, `${up}../`)}</div>\n`;
        const id = `live-${++count}`;
        const script = `const element = document.getElementById("${id}");\n${text.replaceAll("</", "<\\/")}`;
        return `${block}<div class="live" id="${id}"></div>\n${count === 1 ? `<script src="${up}qmkit-demos.js" defer></script>\n` : ""}<script type="module">\n${script}\n</script>\n`;
      },
      table({ header, rows }) {
        const cells = (row, tag) => `<tr>${row.map((c) => `<${tag}>${this.parser.parseInline(c.tokens)}</${tag}>`).join("")}</tr>`;
        const words = header.some((c) => c.text) ? `<thead>${cells(header, "th")}</thead>` : "";
        return `<div class="table" tabindex="0"><table>${words}<tbody>${rows.map((r) => cells(r, "td")).join("\n")}</tbody></table></div>\n`;
      },
      html: ({ text }) => (/^<!--[\s\S]*-->\s*$/.test(text) ? "" : fail(`no HTML in the pages: ${text}`)),
    },
  });
  const body = tabs(md.parse(source));
  if (headings.filter((h) => h.depth === 1).length !== 1) fail("a page has one title");
  const first = /<p>([\s\S]*?)<\/p>/.exec(body)?.[1] ?? "";
  return { ...page, body, headings, links, title: headings[0].html, about: /^[\s\S]*?[.?!](?=\s|$)/.exec(plain(first))?.[0] ?? plain(first) };
}

let names;
const demoNames = () => {
  if (names) return names;
  media();
  return (names = readdirSync(join(root, "demos/thumbs")).map((f) => f.split(".")[0]));
};

/** Puts neighbouring blocks of code in different languages behind buttons, but for the shell, whose commands are a step of their own. Without a script they stay one under the other. */
export const tabs = (html) => html.replace(/(?:<pre data-lang="(?!Shell")[^"]+"><code>(?:(?!<\/pre>)[\s\S])*<\/pre>\n){2,}(?!<div class="live")/g, (run) => {
  const langs = [...run.matchAll(/data-lang="([^"]+)"/g)].map((m) => m[1]);
  return new Set(langs).size === langs.length ? `<div class="tabs">\n${run}</div>\n` : run;
});

const menu = (here) => CONTENTS.map(([group, its]) => `<h2>${safe(group)}</h2>\n<ul>\n${its.map(([slug, , short]) => {
  const to = here ? `../${slug && `${slug}/`}` : slug ? `${slug}/` : "./";
  return `<li><a href="${to}"${slug === here ? ' aria-current="page"' : ""}>${safe(short)}</a></li>`;
}).join("\n")}\n</ul>`).join("\n");

const around = (page) => {
  const i = pages.findIndex((p) => p.slug === page.slug);
  const link = (p, rel, words) => (p ? `<a rel="${rel}" href="${page.slug ? "../" : ""}${p.slug && `${p.slug}/`}"><span>${words}</span> ${safe(p.short)}</a>` : "<span></span>");
  return `<nav class="next" aria-label="Next and previous page">${link(pages[i - 1], "prev", "Before")}${link(pages[i + 1], "next", "Next")}</nav>`;
};

export const html = (page) => {
  const up = page.slug ? "../" : "";
  const parts = page.headings.filter((h) => h.depth === 2);
  return `<!DOCTYPE html>
<html lang="en" ${dress("QMKit")}>
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${page.slug ? `${safe(plain(page.title))} · ` : ""}QMKit documentation</title>
<meta name="description" content="${safe(page.about)}">
${dressed}
${fonts({ maths: true })}
<link rel="stylesheet" href="${up}style.css">
<link rel="alternate" type="text/markdown" href="${up}${mdOf(page)}" title="This page as Markdown">
${MOVED[page.slug] ? `<script>
{
  const to = ${JSON.stringify(MOVED[page.slug])}[location.hash.slice(1)];
  if (to) location.replace("../" + to);
}
</script>
` : ""}</head>
<body>
<a class="skip" href="#text">Skip to the text</a>
${docBar({ kit: "QMKit", up, code: REPO, look: button })}
<div class="page">
<details class="menu" open><summary>All pages</summary><nav aria-label="Pages">
${menu(page.slug)}
</nav></details>
<main id="text">
<h1>${page.title}</h1>
${parts.length > 2 ? `<details class="parts"${parts.length > 12 ? " open" : ""}><summary>On this page</summary><ul>\n${parts.map((h) => `<li><a href="#${safe(h.id)}">${h.html}</a></li>`).join("\n")}\n</ul></details>\n` : ""}${page.body}
${around(page)}
<footer><a href="${REPO}/blob/main/${page.file}">This page's source</a>, or <a href="${up}${mdOf(page)}">as Markdown</a> for a program to read. MIT licence. A mistake here? <a href="${REPO}/issues">Tell us on GitHub</a>.</footer>
</main>
</div>
${foot({ kit: "QMKit", links: [[up || "./", "Documentation"], [REPO, "Code"]] })}
<script src="${up}page.js"></script>
</body>
</html>
`;
};

export function check(read) {
  const found = new Map(read.map((p) => [p.slug, new Set(p.headings.map((h) => h.id))]));
  for (const p of read) for (const [slug, hash] of p.links) {
    if (hash && !found.get(slug).has(hash)) throw new Error(`${p.file}: ${pages.find((q) => q.slug === slug).file} has no heading #${hash}`);
  }
}

export function write(out) {
  const all = pages.map(read);
  check(all);
  for (const page of all) {
    const to = join(out, page.slug);
    mkdirSync(to, { recursive: true });
    writeFileSync(join(to, "index.html"), html(page));
    writeFileSync(join(out, mdOf(page)), markdown(page));
  }
  writeFileSync(join(out, "llms.txt"), llms(all));
  writeFileSync(join(out, "style.css"), docsCss() + printed);
  writeFileSync(join(out, "page.js"), docsScript());
  cpSync(join(root, "docs/figures"), join(out, "figures"), { recursive: true });
  cpSync(join(root, "dist/qmkit-demos.js"), join(out, "qmkit-demos.js"));
  fresh(out);
  return all;
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  if (!process.argv[2]) throw new Error("usage: node tools/docs/build.mjs OUT");
  console.log(`${write(process.argv[2]).length} pages of documentation written to ${process.argv[2]}`);
}
