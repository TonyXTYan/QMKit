// Everything a project needs to use the demos. docs/demos.md says how.

import * as qm from "../js/qmkit.js";
import { demos, find } from "./all.js";
import * as draw from "./kit/draw.js";
import { mount as mountDemo } from "./kit/mount.js";
import { Run } from "./kit/run.js";
import { still as stillOf } from "./kit/still.js";
import { component, register } from "./texcast.js";

/** A demo by its name, or a demo of your own as `define` gives it. */
const pick = (it) => {
  const demo = typeof it === "string" ? find(it) : it;
  if (!demo) throw new RangeError(`no demo called "${it}": there are ${demos.map((d) => d.name).join(", ")}`);
  return demo;
};
export const mount = (element, demo, options) => mountDemo(element, pick(demo), options);
export const still = (demo, options) => stillOf(pick(demo), options);
export const run = (demo, params, options) => new Run(pick(demo), params, options);

export { STORY, choice, define, range } from "./kit/define.js";
export { canvas, cloud, surface } from "./kit/pictures.js";
export { controls, numbers, panel, words } from "./kit/panel.js";
export { component, demos, draw, qm, register };
