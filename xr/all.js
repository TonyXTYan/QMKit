// The scenes, in the order of their cards.

import sculptor from "./sculptor.js";
import bell from "./bell.js";

export const scenes = [sculptor, bell];
export const find = (name) => scenes.find((s) => s.name === name);
