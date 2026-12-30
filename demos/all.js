// Every demo, in the order of the grid, which has a part for each `kind`. A new one is a file of its own, called by its
// name, and a line in each list here; its page follows by itself. A page that shows one demo loads that one alone: open.js.

import bell from "./bell.js";
import blochOscillations from "./bloch-oscillations.js";
import bloch from "./bloch.js";
import bowling from "./bowling.js";
import bragg from "./bragg.js";
import calmCondensate from "./calm-condensate.js";
import carpet from "./carpet.js";
import cat from "./cat.js";
import catchElectron from "./catch.js";
import collapse from "./collapse.js";
import condensate from "./condensate.js";
import coolingArcade from "./cooling-arcade.js";
import decoherence from "./decoherence.js";
import densityMatrix from "./density-matrix.js";
import eigenstates from "./eigenstates.js";
import epr from "./epr.js";
import eraser from "./eraser.js";
import feedbackCooling from "./feedback-cooling.js";
import quantumMeasurement from "./quantum-measurement.js";
import fermiSea from "./fermi-sea.js";
import fourierFlight from "./fourier-flight.js";
import galton from "./galton.js";
import gateNoughts from "./gate-noughts.js";
import ghost from "./ghost.js";
import golf from "./golf.js";
import gravityEntanglement from "./gravity-entanglement.js";
import grover from "./grover.js";
import hanburyBrownTwiss from "./hanbury-brown-twiss.js";
import hofstadter from "./hofstadter.js";
import hongOuMandel from "./hong-ou-mandel.js";
import hydrogen from "./hydrogen.js";
import interferometer from "./interferometer.js";
import interpretations from "./interpretations.js";
import ionGate from "./ion-gate.js";
import jaynesCummings from "./jaynes-cummings.js";
import laser from "./laser.js";
import laserAmplifier from "./laser-amplifier.js";
import noether from "./noether.js";
import noughts from "./noughts.js";
import numberStates from "./number-states.js";
import pathIntegral from "./path-integral.js";
import periodic from "./periodic.js";
import perturbation from "./perturbation.js";
import polarisers from "./polarisers.js";
import pool from "./pool.js";
import quantumFluid from "./quantum-fluid.js";
import slabSound from "./slab-sound.js";
import quantumField from "./quantum-field.js";
import qubitDecoherence from "./qubit-decoherence.js";
import referenceFrames from "./reference-frames.js";
import sandbox from "./sandbox.js";
import scars from "./scars.js";
import standardModel from "./standard-model.js";
import sculptor from "./sculptor.js";
import shor from "./shor.js";
import aharonovBohm from "./aharonov-bohm.js";
import doubleSlit from "./double-slit.js";
import spdc from "./spdc.js";
import squeezing from "./squeezing.js";
import starlight from "./starlight.js";
import sternGerlach from "./stern-gerlach.js";
import stirapCourier from "./stirap-courier.js";
import superposedBragg from "./superposed-bragg.js";
import symmetry from "./symmetry.js";
import teleportation from "./teleportation.js";
import topologicalConveyor from "./topological-conveyor.js";
import tunnelling from "./tunnelling.js";
import universe from "./universe.js";
import zeno from "./zeno.js";
import { know } from "./kit/known.js";

export const demos = [
  tunnelling, doubleSlit, interpretations, pathIntegral, aharonovBohm, hofstadter, carpet, blochOscillations, cat, decoherence, quantumField, qubitDecoherence, collapse, hydrogen,
  bloch, jaynesCummings, zeno, polarisers, epr, bell, eraser, ghost, spdc, hongOuMandel, referenceFrames, gravityEntanglement,
  grover, shor, ionGate,
  hanburyBrownTwiss, condensate, fermiSea, calmCondensate, feedbackCooling, slabSound, quantumMeasurement, sternGerlach, squeezing, teleportation, noether, symmetry,
  sandbox, laser, laserAmplifier, universe, eigenstates, fourierFlight, bowling, golf, galton, sculptor, catchElectron, coolingArcade, interferometer, stirapCourier, topologicalConveyor, noughts, starlight, periodic, pool, gateNoughts,
  densityMatrix, numberStates,
  quantumFluid, scars, standardModel,
  bragg, superposedBragg, perturbation,
];
demos.forEach(know);
export const find = (name) => demos.find((demo) => demo.name === name);
