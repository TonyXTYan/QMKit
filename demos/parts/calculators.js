// Under the settings of demos/standard-model.js: a part to open, for taking the reaction on the board to another program. handoff-view.js fills it.
// Only the site calls this.

import { make, put } from "../kit/controls.js";
import { inside } from "./handoff-later.js";

export function calculators(view, parent) {
  const box = make("details", "calculators bench", parent);
  make("summary", "", box, "Check it in another calculator");
  const inner = make("div", "rows", box);
  const words = make("p", "key", inner);
  words.setAttribute("role", "status");
  let asked = false;
  box.addEventListener("toggle", async () => {
    if (!box.open || asked) return;
    asked = true;
    try {
      const { fill } = await inside();
      words.remove();
      fill(view, box, inner);
    } catch {
      put(words, "This part could not be fetched. Load the page again to try once more.");
    }
  });
  const show = () => {
    const { frame, params } = view.shown ?? {};
    box.hidden = !frame || (params.view !== "sandbox" && !frame.book);
  };
  view.on("frame", show);
  show();
}
