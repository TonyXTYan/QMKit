// Under the settings of demos/standard-model.js: the reaction on the board as a file for other programs, to copy or to save. What stands in it is worked out in handoff.js.
// Only the site calls this.

import { make, put } from "../kit/controls.js";
import { PROGRAMS, handoff } from "./handoff.js";

const button = (parent, text, press) => {
  const b = make("button", "", parent, text);
  b.type = "button";
  b.addEventListener("click", press);
  return b;
};
const WORDS = {
  madgraph: "Draws all diagrams, and works out the rate by trying events. The file sets it to the lab's masses and strengths, and says what the lab has for the same.",
  feyncalc: "Works out |ℳ|² as a formula, in Mathematica. The file ends with its number at this energy and angle, and the lab's below it.",
};

export function calculators(view, parent) {
  const box = make("details", "calculators bench", parent);
  make("summary", "", box, "Check it in another calculator");
  const inner = make("div", "rows", box);
  const row = make("div", "line", inner);
  const pick = make("select", "", row);
  pick.setAttribute("aria-label", "Program");
  pick.append(...Object.entries(PROGRAMS).map(([value, { name }]) => Object.assign(document.createElement("option"), { value, textContent: name })));
  const away = Object.assign(make("a", "", row, "Get it"), { target: "_blank", rel: "noopener" });
  const words = make("p", "key", inner);
  const text = Object.assign(make("textarea", "", inner), { rows: 10, readOnly: true, spellcheck: false, wrap: "off" });
  text.setAttribute("aria-label", "The file for it");
  const last = make("div", "line", inner);
  const said = make("p", "key", inner, "");
  said.setAttribute("role", "status");
  let now = null;
  button(last, "Copy", async () => {
    try {
      await (box.ownerDocument.defaultView ?? globalThis).navigator.clipboard.writeText(now.text); // of the window that it is in
      put(said, "Copied.");
    } catch {
      put(said, "This browser doesn't let a page copy. Select the text instead.");
    }
  });
  button(last, "Save", () => {
    const link = Object.assign(document.createElement("a"), { href: URL.createObjectURL(new Blob([now.text], { type: "text/plain" })), download: now.file });
    link.click();
    setTimeout(() => URL.revokeObjectURL(link.href), 1000);
  });

  let was = "";
  const show = () => {
    const { frame, params } = view.shown ?? {};
    const sandbox = Boolean(frame) && (params.view === "sandbox" || Boolean(frame.book));
    box.hidden = !sandbox;
    if (!sandbox || !box.open) return;
    const it = frame.numbers;
    const key = it ? `${pick.value} ${it.codes} ${frame.of} ${it.E} ${it.angle}` : `${pick.value} none`;
    if (key === was) return;
    was = key;
    now = it ? handoff(pick.value, it.codes.slice(0, frame.of), it.codes.slice(frame.of), { E: frame.of > 1 ? it.E : null, angle: it.angle }) : null;
    const { page, run } = PROGRAMS[pick.value];
    away.href = page;
    put(words, now ? `${WORDS[pick.value]} ${run}` : "There is a file as soon as the board has a whole diagram without loops that can happen at this energy.");
    text.hidden = !now;
    last.hidden = !now;
    put(said, "");
    if (text.value !== (now?.text ?? "")) text.value = now?.text ?? "";
  };
  pick.addEventListener("change", show);
  box.addEventListener("toggle", show);
  view.on("frame", show);
  show();
}
