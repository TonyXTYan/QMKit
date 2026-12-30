// The recorded thumbnails, demos/thumbs/ and xr/thumbs/, and the live version of the front page's film, films/. They are kept on the branch assets-only, away from the source, and
// assets-only.lock names the commit of it that belongs to this one. Git ignores the three folders here.
//
//     node tools/media.mjs       puts them in their folders
//
// The builds and the tests do that by themselves. It takes a network once, where this clone hasn't the commit yet. A thumbnail that was
// just recorded stays until the lock names another commit. How to add one: docs/demos.md, "Writing a lab".

import { execFileSync } from "node:child_process";
import { existsSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { take } from "./pages/assets.mjs";

const root = fileURLToPath(new URL("..", import.meta.url));
export const FOLDERS = ["demos/thumbs", "xr/thumbs", "films"];
const stamp = join(root, "xr/thumbs/.commit"); // which commit the folders are from
const listed = (commit) => execFileSync("git", ["-C", root, "ls-tree", "-r", "--name-only", commit, "--", ...FOLDERS], { encoding: "utf8", stdio: ["ignore", "pipe", "ignore"] }).split("\n").filter(Boolean);

export function media() {
  const commit = readFileSync(join(root, "assets-only.lock"), "utf8").trim();
  const was = existsSync(stamp) ? readFileSync(stamp, "utf8").trim() : "";
  if (was === commit && FOLDERS.every((it) => existsSync(join(root, it)))) return;
  take({ root, files: [], out: root }); // brings the commit here
  const files = listed(commit);
  take({ root, files: files.map((it) => [it]), out: root });
  if (was) { // what the commit before had and this one hasn't
    let old = [];
    try { old = listed(was); } catch { /* it is not in this clone any more */ }
    for (const it of old) if (!files.includes(it)) rmSync(join(root, it), { force: true });
  }
  writeFileSync(stamp, `${commit}\n`);
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) media();
