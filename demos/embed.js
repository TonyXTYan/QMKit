// The script of the page of a demo that is made for a frame on another page: embed/<name>/, which tools/pages.mjs writes. The picture
// fills the frame, and its address says how it is set up: docs/embed.md. Nothing is kept between visits, so an address always shows the
// same thing.

import { find } from "./all.js";
import { read } from "./kit/given.js";
import { mount, playButton } from "./kit/mount.js";
import { controls } from "./kit/panel.js";

/** Starts the demo in `page`, the body, as an address has it. */
export function start(demo, page, search) {
  const { options, parts, wrong } = read(demo, search);
  for (const why of wrong) console.warn(`QMKit, ${demo.name}: ${why}`);
  const { buttons, caption = false, controls: form = false, link = true } = parts;
  page.dataset.theme = options.theme ?? "dark";
  const main = page.querySelector("main");
  const stage = Object.assign(document.createElement("div"), { className: "stage" });
  main.append(stage);
  const view = mount(stage, demo, { ...options, buttons: buttons ?? !demo.bare, caption });
  // A demo that wants none on its picture has its Play below it, as on its own page.
  if (demo.bare && buttons === undefined) {
    const row = Object.assign(document.createElement("div"), { className: "buttons inline" });
    main.append(row);
    playButton(view, row);
  }
  if (form) controls(view, main);
  page.querySelector("footer").hidden = !link;
  return view;
}

const { demo } = document.body.dataset;
if (demo) start(find(demo), document.body, location.search);
