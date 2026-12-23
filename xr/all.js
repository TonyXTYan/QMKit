// The scenes, in the order of their cards.

import sculptor from "./sculptor.js";

export const scenes = [sculptor];
export const find = (name) => scenes.find((s) => s.name === name);
