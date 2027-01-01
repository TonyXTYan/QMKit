// The page where the front page's film can be stopped, turned and changed. It is the live deck of examples/texcast/revolutions/, which TeXCast makes as one file, so it is on the
// branch assets-only like the film itself: films/quantum-revolutions.html. Here it gets the head that a page of the site has, and the way to the video, for computers that are too slow.
//
//     node tools/film_page.mjs OUT THUMBS     OUT/index.html, where THUMBS is the way from there to the thumbnails. tools/build_site.sh does this

import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { media } from "./media.mjs";

const NAME = "quantum-revolutions";
const HEAD = `<title>Quantum revolutions to play with | QMKit</title>
<meta name="description" content="Seven quantum revolutions in 30 seconds, drawn live by QMKit: stop anywhere, turn the scene and change it, from the double slit to a teleported cat.">
<meta name="color-scheme" content="dark">
<link rel="home" href="../" title="QMKit">
<!-- Made with TeXCast, https://github.com/TonyXTYan/TeXCast. How: https://github.com/TonyXTYan/QMKit/tree/main/examples/texcast/revolutions -->`;

/** The deck as a page of the site. */
export function page(deck, thumbs) {
  const swap = (text, from, to) => {
    if (text.split(from).length !== 2) throw new Error(`the live film should have ${from} once: see examples/texcast/revolutions/README.md`);
    return text.replace(from, () => to);
  };
  const now = deck.replaceAll("/QMKit/demo/", "/QMKit/lab/"); // the deck on assets-only may be from before the labs moved
  return swap(swap(now, "<title>TeXCast deck</title>", HEAD), `&quot;${NAME}.mp4&quot;`, `&quot;${thumbs}/${NAME}.mp4&quot;`);
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [out, thumbs] = process.argv.slice(2);
  if (!out || !thumbs) throw new Error("usage: node tools/film_page.mjs OUT THUMBS");
  media();
  mkdirSync(out, { recursive: true });
  writeFileSync(join(out, "index.html"), page(readFileSync(fileURLToPath(new URL(`../films/${NAME}.html`, import.meta.url)), "utf8"), thumbs));
}
