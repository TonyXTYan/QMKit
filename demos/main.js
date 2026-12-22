// The gallery's page: a tab for every demo in all.js, and the colour wheel at the top. Everything else comes from the demos.

import { demos } from "./all.js";
import { place } from "./gallery.js";
import { css, phaseColour } from "./kit/colour.js";
import { start } from "./tabs.js";

for (const demo of demos) place(demo);
start();

const c = document.getElementById("wheel").getContext("2d");
const r = 36;
for (let i = 0; i < 180; i++) {
  const a = (i * Math.PI) / 90;
  c.beginPath();
  c.arc(r, r, r - 7, -a - 0.03, -a + 0.03);
  c.strokeStyle = css(phaseColour(Math.cos(a), Math.sin(a)));
  c.lineWidth = 13;
  c.stroke();
}
