// What a page can put beside a demo's picture: what it means, what to change and what comes out, made from the demo's own words and
// settings. Plain elements with class names and no styles; the gallery's style.css is one way to dress them.

import { STORY } from "./define.js";
import { advanced } from "./advanced.js";
import { controls, make, put } from "./controls.js";
import { playButton } from "./mount.js";
import { saving } from "./saving.js";

const follow = (view, show) => {
  view.on("frame", show);
  if (view.shown) show();
};

/** The title and a few sentences, one of which follows what is going on. */
export function words(view, parent, { heading = "h2" } = {}) {
  const box = make("div", "words", parent);
  make(heading, "", box, view.demo.title);
  for (const text of view.demo.words) {
    const p = make("p", "", box, text === STORY ? "" : text);
    if (text === STORY) follow(view, () => put(p, view.caption));
  }
  return box;
}

/** The result in large, a chart where there is one, the time where it can be chosen, and a list of figures. */
export function numbers(view, parent) {
  const { demo } = view;
  const box = make("div", "numbers", parent);
  const figure = make("div", "figure", box);
  const [value, unit] = [make("b", "", figure), make("span", "", figure)];
  figure.insertBefore(document.createTextNode(" "), unit);
  let bar = null;
  if (demo.pictures.chart && demo.shape !== "desk") view.show(make("div", "chart", box), "chart");
  const key = make("p", "key", box);
  let time = null;
  if (demo.scrub) {
    const row = make("label", "slide", box);
    make("span", "", row, demo.scrub.label ?? "Time");
    const output = make("output", "", row);
    const input = make("input", "", row);
    Object.assign(input, { type: "range", min: 0, step: demo.scrub.step });
    input.setAttribute("aria-label", demo.scrub.label ?? "Time"); // the label around them names the value beside it
    input.dataset.param = "time";
    input.addEventListener("input", () => view.seek(+input.value));
    input.addEventListener("pointerdown", () => view.hold(true));
    for (const end of ["pointerup", "pointercancel", "change"]) input.addEventListener(end, () => view.hold(false));
    time = () => {
      output.value = demo.scrub.text(view.t, view.params);
      input.max = view.end;
      input.value = view.t;
      input.setAttribute("aria-valuetext", output.value);
    };
  }
  if (demo.bare) playButton(view, make("div", "buttons inline", box));
  const list = make("dl", "", box);
  const rows = new Map();
  follow(view, () => {
    const { frame, params } = view.shown;
    const told = demo.tell(frame, params);
    put(value, told.figure?.[0] ?? "");
    put(unit, told.figure?.[1] ?? "");
    if (told.bar) {
      if (!bar) {
        const e = make("div", "bar");
        e.setAttribute("aria-hidden", "true");
        figure.after(e);
        bar = [make("i", "", e), make("u", "", e)];
      }
      const share = (v) => `${(100 * Math.min(Math.max(v, 0), 1)).toFixed(1)}%`;
      bar[0].style.width = share(told.bar.value);
      bar[1].hidden = told.bar.mark === null;
      bar[1].style.left = share(told.bar.mark ?? 0);
    }
    key.hidden = !told.key;
    put(key, told.key ?? "");
    const now = told.rows ?? [];
    const named = new Set(now.map(([name]) => name));
    for (const [name, [row]] of rows) if (!named.has(name)) row.hidden = true; // a row whose name has changed, for one
    let above = null;
    for (const [name, text] of now) {
      if (!rows.has(name)) {
        const row = make("div", "", list);
        if (above) above.after(row);
        else list.prepend(row);
        make("dt", "", row, name);
        rows.set(name, [row, make("dd", "", row)]);
      }
      const [row, dd] = rows.get(name);
      row.hidden = text === null;
      put(dd, text ?? "");
      above = row;
    }
    time?.();
  });
  return box;
}

/**
 * All three side by side, and under them two parts that start out closed: more to set and to read, and pictures and films to save. `heading`
 * is the element of the title, "h2" unless told otherwise, and `more: false` leaves the two out. For a demo of the shape "desk" they stand one above the
 * other, for a column beside the picture, and everything else goes in a box of its own under the two.
 */
export function panel(view, parent, { more = true, ...options } = {}) {
  const box = make("div", "panel", parent);
  if (view.demo.shape === "desk") return desk(view, box, parent, more, options);
  words(view, box, options);
  controls(view, box);
  numbers(view, box);
  if (more) {
    const under = make("div", "more", box);
    advanced(view, under);
    saving(view, under);
  }
  return box;
}

function desk(view, box, parent, more, { heading = "h2" }) {
  const { demo } = view;
  make(heading, "", box, demo.title);
  controls(view, box);
  numbers(view, box);
  const story = make("p", "story", box);
  follow(view, () => put(story, view.caption));
  const under = make("div", "under", parent);
  const again = make("p", "story", under); // where the column is too short for it, the style sheet shows this one
  follow(view, () => put(again, view.caption));
  for (const text of demo.words) if (text !== STORY) make("p", "", under, text);
  if (more) {
    const parts = make("div", "more", under);
    advanced(view, parts);
    saving(view, parts);
  }
  return box;
}
