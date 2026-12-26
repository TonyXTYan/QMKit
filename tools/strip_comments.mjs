// Remove comments from site copies, never from source files or standalone bundles.
// Using parser ranges protects strings, regular expressions, template literals and shader text.
import { readFileSync, writeFileSync, readdirSync, statSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { parse } from "./vendor/acorn.mjs";

const licence = readFileSync(new URL("../LICENSE", import.meta.url), "utf8").trimEnd().split("\n").map(line => `// ${line}`.trimEnd()).join("\n");
export function stripComments(source) {
  const comments = [];
  parse(source, { ecmaVersion: "latest", sourceType: "module", onComment: comments });
  const licenceAt = source.indexOf(licence);
  let result = "", at = 0;
  for (const { start, end, value } of comments) {
    if ((licenceAt >= 0 && start >= licenceAt && end <= licenceAt + licence.length) || /@(?:licen[cs]e|preserve)\b|copyright/i.test(value) || /^!/.test(value)) continue;
    result += source.slice(at, start);
    // A comment may separate two tokens, or supply the line terminator needed by automatic semicolon insertion.
    result += source.slice(start, end).match(/\r\n|[\r\n\u2028\u2029]/g)?.join("") || " ";
    at = end;
  }
  return result + source.slice(at);
}

function stripTree(dir) {
  for (const name of readdirSync(dir)) {
    const file = join(dir, name);
    if (statSync(file).isDirectory()) stripTree(file);
    else if (name.endsWith(".js")) {
      const source = readFileSync(file, "utf8");
      try { writeFileSync(file, stripComments(source)); }
      catch (cause) { throw new Error(`Cannot strip comments from ${file}`, { cause }); }
    }
  }
}
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) stripTree(process.argv[2]);
