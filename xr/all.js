// The scenes, in the order of their cards.

import bell from "./bell.js";
import condensate from "./condensate.js";
import sculptor from "./sculptor.js";

export const scenes = [sculptor, condensate, bell];
export const find = (name) => scenes.find((s) => s.name === name);
