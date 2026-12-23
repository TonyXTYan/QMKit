// Every demo, in the order of the grid, which has a part for each `kind`. A new one is a file of its own and a line in each list here; its page follows by itself.

import bell from "./bell.js?v=a605257e84";
import blochOscillations from "./bloch-oscillations.js?v=a605257e84";
import bloch from "./bloch.js?v=a605257e84";
import bowling from "./bowling.js?v=a605257e84";
import bragg from "./bragg.js?v=a605257e84";
import carpet from "./carpet.js?v=a605257e84";
import cat from "./cat.js?v=a605257e84";
import catchElectron from "./catch.js?v=a605257e84";
import condensate from "./condensate.js?v=a605257e84";
import eigenstates from "./eigenstates.js?v=a605257e84";
import eraser from "./eraser.js?v=a605257e84";
import galton from "./galton.js?v=a605257e84";
import ghost from "./ghost.js?v=a605257e84";
import golf from "./golf.js?v=a605257e84";
import grover from "./grover.js?v=a605257e84";
import hanburyBrownTwiss from "./hanbury-brown-twiss.js?v=a605257e84";
import hongOuMandel from "./hong-ou-mandel.js?v=a605257e84";
import hydrogen from "./hydrogen.js?v=a605257e84";
import interferometer from "./interferometer.js?v=a605257e84";
import ionGate from "./ion-gate.js?v=a605257e84";
import noughts from "./noughts.js?v=a605257e84";
import pathIntegral from "./path-integral.js?v=a605257e84";
import periodic from "./periodic.js?v=a605257e84";
import referenceFrames from "./reference-frames.js?v=a605257e84";
import sandbox from "./sandbox.js?v=a605257e84";
import sculptor from "./sculptor.js?v=a605257e84";
import shor from "./shor.js?v=a605257e84";
import { aharonovBohm, doubleSlit } from "./slits.js?v=a605257e84";
import squeezing from "./squeezing.js?v=a605257e84";
import starlight from "./starlight.js?v=a605257e84";
import sternGerlach from "./stern-gerlach.js?v=a605257e84";
import superposedBragg from "./superposed-bragg.js?v=a605257e84";
import teleportation from "./teleportation.js?v=a605257e84";
import tunnelling from "./tunnelling.js?v=a605257e84";
import zeno from "./zeno.js?v=a605257e84";

export const demos = [
  tunnelling, doubleSlit, pathIntegral, aharonovBohm, carpet, blochOscillations, cat, hydrogen,
  bloch, zeno, bell, eraser, ghost, hongOuMandel, referenceFrames,
  grover, shor, ionGate,
  hanburyBrownTwiss, condensate, sternGerlach, squeezing, teleportation,
  sandbox, eigenstates, bowling, golf, galton, sculptor, catchElectron, interferometer, noughts, starlight, periodic,
  bragg, superposedBragg,
];
export const find = (name) => demos.find((demo) => demo.name === name);
