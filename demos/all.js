// Every demo, in the order of the grid. A new one is a file of its own and a line in each list here; its page follows by itself.

import bell from "./bell.js";
import blochOscillations from "./bloch-oscillations.js";
import bloch from "./bloch.js";
import carpet from "./carpet.js";
import cat from "./cat.js";
import condensate from "./condensate.js";
import eraser from "./eraser.js";
import ghost from "./ghost.js";
import grover from "./grover.js";
import hanburyBrownTwiss from "./hanbury-brown-twiss.js";
import hongOuMandel from "./hong-ou-mandel.js";
import hydrogen from "./hydrogen.js";
import ionGate from "./ion-gate.js";
import pathIntegral from "./path-integral.js";
import referenceFrames from "./reference-frames.js";
import shor from "./shor.js";
import { aharonovBohm, doubleSlit } from "./slits.js";
import squeezing from "./squeezing.js";
import sternGerlach from "./stern-gerlach.js";
import teleportation from "./teleportation.js";
import tunnelling from "./tunnelling.js";
import zeno from "./zeno.js";

export const demos = [
  tunnelling, doubleSlit, pathIntegral, aharonovBohm, carpet, blochOscillations, cat, hydrogen,
  bloch, zeno, bell, eraser, ghost, hongOuMandel, referenceFrames,
  grover, shor, ionGate,
  hanburyBrownTwiss, condensate, sternGerlach, squeezing, teleportation,
];
export const find = (name) => demos.find((demo) => demo.name === name);
