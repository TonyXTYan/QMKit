// The list of every demo's settings on the page docs/settings.md, made from demos/all.js as the documentation is built, so that it is
// never behind. It is Markdown, and tools/docs/build.mjs puts it where the page has LIST.

import { demos } from "../../demos/all.js";
import { defaults } from "../../demos/kit/define.js";

export const LIST = "<!-- every demo, from tools/docs/settings.mjs -->";
const SITE = "https://tonyxtyan.github.io/QMKit/";

/** Words as a cell of a table has them. A formula in them stays LaTeX. */
const cell = (text) => String(text).split(/(\$[^$]+\$)/).map((part, i) => (i % 2 ? part.replaceAll("|", "\\vert ") : part.replaceAll("|", "\\|").replace(/([*_<>[\]])/g, "\\$1"))).join("");
const text = (it, params) => (typeof it === "function" ? it(params) : it);

/** What to write for a demo in a page, on a slide and in a script, with these settings. */
export const uses = (demo, params = {}) => {
  const all = Object.entries(params);
  return {
    html: `<iframe src="${SITE}embed/${demo.name}/${all.length ? `?${all.map(([k, v]) => `${k}=${encodeURIComponent(v)}`).join("&")}` : ""}" title="${demo.title}"\n  style="width: 100%; height: 480px; border: 0" loading="lazy"></iframe>`,
    latex: `\\Component[in=figure,align=center,script=qmkit-demos.js,width=88,height=56,\n  params={${all.map(([k, v]) => `${k}=${v}`).join(",")}}]{qmkit-${demo.name}}`,
    js: `QMKitDemos.mount(element, "${demo.name}", { params: { ${all.map(([k, v]) => `${k}: ${JSON.stringify(v)}`).join(", ")} } });`,
  };
};

/** The unit that a slider's own words give a value, if they show the number that is to be written: "°" from "40°, reads the path". */
const unitAt = (p, v, start) => {
  const [, formula, number, unit] = /^(\$?)([−-]?[\d.]+)(?:\\,)?([^,]*)/.exec(p.text(v, start)) ?? [];
  return number !== undefined && Math.abs(Number(number.replace("−", "-"))) === Math.abs(v) ? `${unit.trim() === "$" ? "" : formula}${unit.trim()}` : null;
};
function range(name, p, start) {
  const at = (v) => ({ ...start, [name]: v });
  const [low, high] = [unitAt(p, p.min, at(p.min)), unitAt(p, p.max, at(p.max))];
  const span = `${p.min} to ${p.max}`;
  if (!high) return span;
  if (low !== null && low !== high) return `${span}, which is ${p.text(p.min, at(p.min))} to ${p.text(p.max, at(p.max))}`; // left and right, for one
  return `${span}${/^([°%]|π$)/.test(high) ? "" : " "}${high}`;
}
function row(name, p, start) {
  const some = { several: "`none`, or any of these with a + between them: ", letters: "`auto`, or one of these for each in turn: " }[p.kind] ?? "";
  const values = p.kind === "range" ? cell(range(name, p, start)) : some + p.options.map(([value, words]) => (String(value) === String(words) ? `\`${value}\`` : `\`${value}\` ${cell(words)}`)).join(", ");
  const label = `${text(p.label, start)}${p.advanced ? " (advanced)" : ""}`;
  return `| \`${name}\` | ${cell(label)} | ${values} | \`${p.value}\` |`;
}
/** What the clock counts, as the end of a sentence: some units are written to follow a number, "0.4 of the run". */
const counts = (unit) => ({ s: "seconds", "of the run": "the share of the run", "of twist": "the amount of twist" })[unit] ?? unit;

function section(demo) {
  const start = defaults(demo);
  const [first, ...others] = Object.keys(demo.pictures);
  const { html, latex, js } = uses(demo, Object.fromEntries(Object.entries(start).slice(0, 2)));
  const end = typeof demo.clock.end === "number" ? `, from 0 to ${demo.clock.end}` : "";
  return `## \`${demo.name}\`

**[${demo.title}](${SITE}demo/${demo.name}/).** ${demo.line}

| Setting | What it is | Values | At first |
|---|---|---|---|
${Object.entries(demo.params).filter(([name]) => name !== demo.sound?.setting).map(([name, p]) => row(name, p, start)).join("\n")}

\`time\` counts ${cell(counts(demo.clock.unit))}${end}.${others.length ? ` \`picture=${others[0]}\` shows its ${others[0]} instead of the ${first}.` : ""}

\`\`\`html
${html}
\`\`\`

\`\`\`latex
${latex}
\`\`\`

\`\`\`js
${js}
\`\`\``;
}
export const list = () => demos.map(section).join("\n\n");
