// The keys of a lab's page, and the list of them in its panel, beside "Advanced". S, F and Escape are heard by the bar over the lab, tools/pages/lab.js, and the arrow keys and
// whatever else a lab has of its own by its picture, which comes first: `keys` of its `hand` says in words what it takes of the keys here. Each key presses a button that is there
// to be seen, so nothing can be done by keys alone.

import { part } from "./kit/advanced.js";
import { make, put } from "./kit/controls.js";

const SLOT = "qmkit-keys";
/** Whether keys count while nothing on the page has the focus, as when it has just been opened. Somebody who speaks to the computer can switch that off: words would press them. */
const loose = {
  get on() {
    try {
      return localStorage.getItem(SLOT) !== "focus";
    } catch {
      return true; // no storage here
    }
  },
  set on(on) {
    try {
      localStorage.setItem(SLOT, on ? "page" : "focus");
    } catch { /* as above */ }
  },
};
const plays = (it) => ["range", "checkbox", "radio"].includes(it.type);
const types = (it) => ["textarea", "select"].includes(it.localName) || (it.localName === "input" && !plays(it)) || Boolean(it.isContentEditable || it.closest?.("dialog"));
/** What the space bar presses by itself. */
const pressed = (it) => ["button", "a", "summary"].includes(it.localName) || (it.localName === "input" && it.type !== "range");
const NAMES = { " ": "Space", "+": "+ and −" };

/** Hears the keys for `view` on its page, where `section` is the lab and `side` its panel, which can be in a window of its own. */
export function keys(view, section, side) {
  const row = view.main.box.querySelector(".qmkit-buttons");
  const line = row?.classList.contains("qmkit-tools") ? null : row;
  const play = section.querySelector(".qmkit-play");
  const again = line?.querySelectorAll("button")[1];
  const more = [...(line?.querySelectorAll("button[aria-keyshortcuts]") ?? [])].map((b) => [b, b.getAttribute("aria-keyshortcuts").toLowerCase()]); // those that the lab gives a key
  const mains = [...(line?.querySelectorAll(".qmkit-main") ?? [])];
  const main = () => mains.find((b) => !b.hidden);
  const bar = (name) => document.querySelector(`.labbar .${name}`);
  const own = () => view.main.picture.hand?.keys ?? {};
  for (const [b, key] of [[play, "P"], [again, "R"], ...mains.map((it) => [it, "Space"]), ...more.map(([it, key]) => [it, key.toUpperCase()])]) {
    b?.setAttribute("aria-keyshortcuts", key);
    if (b) b.title = `Key: ${key}`;
  }

  let clicked = false; // a button that a mouse has pressed keeps the focus, and the space bar is not meant for it
  let swallow = false;
  const hear = (e) => {
    if (e.key === "Tab") clicked = false;
    if (e.defaultPrevented || e.ctrlKey || e.metaKey || e.altKey || typeof e.key !== "string") return;
    const it = e.target;
    if (types(it)) return;
    const nowhere = it === document.body || it === document.documentElement;
    if (nowhere ? !loose.on : ![".demo", ".labbar", ".beside"].some((place) => it.closest?.(place))) return;
    const key = e.key.toLowerCase();
    if (key === " " && (e.shiftKey || (pressed(it) && !(clicked && it.closest(".stage"))))) return;
    if (key in own()) {
      const { canvas } = view.main;
      if (it !== canvas) { // as if it had been clicked before, so that it also hears when the key is let go
        canvas.focus({ preventScroll: true });
        canvas.dispatchEvent(new e.constructor(e.type, e));
      }
      return e.preventDefault(); // it has no use for the key now, and the page must not scroll
    }
    const b = { ...Object.fromEntries(more.map(([it, key]) => [key, it])), " ": main() ?? play, p: play, r: again, ...(nowhere && { s: bar("side"), f: bar("full") }) }[key];
    if (!b || b.hidden) return;
    e.preventDefault();
    swallow = key === " ";
    if (!e.repeat) b.click();
  };
  const up = (e) => {
    if (swallow && e.key === " ") e.preventDefault(); // or Firefox presses the button that has the focus too
    swallow = false;
  };
  for (const place of [side, document]) { // the panel hears for itself while it is in another window
    place.addEventListener("keydown", hear);
    place.addEventListener("keyup", up);
    place.addEventListener("pointerdown", () => (clicked = true));
  }

  const list = () => {
    const its = own();
    const { canvas, picture, turns } = view.main;
    const all = {
      " ": main()?.textContent ?? "Pause or play", p: "Pause or play", ...(again && { r: again.textContent }),
      ...Object.fromEntries(more.filter(([it]) => !it.hidden).map(([it, key]) => [key, it.textContent])),
      ...(bar("side") && { s: "Hide or show the settings" }), ...(bar("full") && { f: "Full screen, or back" }),
      ...its, ...(turns && picture.closer && { "+": "Closer, or further away" }),
    };
    // The words that describe the picture to somebody who can't see it say what its keys do.
    const says = (canvas.getAttribute("aria-label") ?? "").split(/(?<=[.:]) /).filter((it) => /\b(arrows?|keys?|keyboard|Enter|Escape)\b/.test(it)).join(" ");
    return { rows: Object.entries(all).map(([key, words]) => [NAMES[key] ?? key.toUpperCase(), words]), says };
  };
  const shown = part(side.querySelector(".more"), "shortcuts", "Keyboard shortcuts", (inside) => {
    const box = make("div", "", inside);
    const table = make("dl", "", box);
    const says = make("p", "", box);
    const stay = make("div", "stay", inside);
    const label = make("label", "", stay);
    const tick = Object.assign(make("input", "", label), { type: "checkbox", checked: loose.on });
    make("span", "", label, "Keys work before the lab has been clicked");
    make("small", "", stay, "Switch this off if you speak to your computer, so that no word presses a key by mistake.");
    tick.addEventListener("input", () => (loose.on = tick.checked));
    let was = "";
    return () => {
      const now = list();
      if (was === (was = JSON.stringify(now))) return;
      table.replaceChildren();
      for (const [key, words] of now.rows) {
        const one = make("div", "", table);
        make("kbd", "", make("dt", "", one), key);
        make("dd", "", one, words);
      }
      says.hidden = !now.says;
      put(says, now.says && `On the picture, once it has been clicked: ${now.says}`);
    };
  });
  view.on("frame", shown.follow);
  return list;
}
