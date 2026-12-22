// Every demo, in the order of the gallery's tabs. A new one is a file of its own and a line in each list here.

import bell from "./bell.js";
import bloch from "./bloch.js";
import carpet from "./carpet.js";
import cat from "./cat.js";
import eraser from "./eraser.js";
import ghost from "./ghost.js";
import hydrogen from "./hydrogen.js";
import { aharonovBohm, doubleSlit } from "./slits.js";
import tunnelling from "./tunnelling.js";

export const demos = [tunnelling, doubleSlit, aharonovBohm, carpet, cat, hydrogen, bloch, bell, eraser, ghost];
export const find = (name) => demos.find((demo) => demo.name === name);
