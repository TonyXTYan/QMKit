// Every demo, in the order of the gallery's tabs. A new one is a file of its own and a line in each list here.

import bell from "./bell.js";
import tunnelling from "./tunnelling.js";

export const demos = [tunnelling, bell];
export const find = (name) => demos.find((demo) => demo.name === name);
