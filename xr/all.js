// The scenes, in the order of their cards.

import condensate from "./condensate.js";
import sculptor from "./sculptor.js";

export const scenes = [sculptor, condensate];
export const find = (name) => scenes.find((s) => s.name === name);
