// Which part of the documentation the page of each lab links to: `[address in docs/, its heading]`. tools/pages.mjs makes the link, and
// tests/docs/pages.test.mjs checks that every lab has one, to a heading that is there.

/** Labs whose physics that part explains. */
const own = {
  tunnelling: ["start/#the-same-barrier-met-by-a-wave-packet", "The same barrier, met by a wave packet"],
  "double-slit": ["evolution/#two-dimensions", "Two dimensions"],
  interpretations: ["interpretations/", "Four stories of one double slit"],
  "path-integral": ["interference/#every-path-adds-an-arrow", "Every path adds an arrow"],
  "aharonov-bohm": ["evolution/#a-magnetic-field", "A magnetic field"],
  carpet: ["states/#adding-states-up", "Adding states up"],
  "bloch-oscillations": ["atoms/#a-particle-in-a-lattice", "A particle in a lattice"],
  cat: ["interference/#a-state-in-two-places-and-how-it-fades", "A state in two places, and how it fades"],
  "qubit-decoherence": ["small-systems/#loss", "Loss"],
  collapse: ["collapse/", "Quantum mechanics or collapse"],
  hydrogen: ["states/#hydrogen", "Hydrogen"],
  bloch: ["atoms/#a-driven-two-level-atom", "A driven two-level atom"],
  "jaynes-cummings": ["quanta/#an-atom-in-a-cavity", "An atom in a cavity"],
  zeno: ["atoms/#watched-atoms", "Watched atoms"],
  "gate-noughts": ["gate-noughts/", "Noughts and crosses with gates"],
  pool: ["quantum-pool/", "Quantum pool"],
  epr: ["epr/", "The EPR argument of 1935"],
  bell: ["interference/#correlations-no-list-can-hold", "Correlations no list can hold"],
  eraser: ["interference/#a-record-of-the-path", "A record of the path"],
  ghost: ["interference/#a-picture-from-light-that-missed-the-object", "A picture from light that missed the object"],
  "hong-ou-mandel": ["interference/#two-photons-one-mirror", "Two photons, one mirror"],
  "reference-frames": ["interference/#the-frame-can-be-in-two-places-too", "The frame can be in two places too"],
  "gravity-entanglement": ["gravity-entanglement/", "Entangled by gravity"],
  grover: ["computing/#searching", "Searching"],
  shor: ["computing/#finding-a-period", "Finding a period"],
  "ion-gate": ["computing/#a-gate-between-two-ions", "A gate between two ions"],
  teleportation: ["computing/#sending-a-state", "Sending a state"],
  "hanbury-brown-twiss": ["atoms/#atoms-that-arrive-together", "Atoms that arrive together"],
  condensate: ["atoms/#atoms-in-one-wave", "Atoms in one wave"],
  "stern-gerlach": ["atoms/#a-big-spin", "A big spin"],
  squeezing: ["atoms/#a-big-spin", "A big spin"],
  "feedback-cooling": ["feedback/", "Measurement and feedback"],
  "calm-condensate": ["feedback/", "Measurement and feedback"],
  eigenstates: ["states/#walls-of-any-shape", "Walls of any shape"],
  "fourier-flight": ["fourier-flight/", "Fourier flight: a playable time-of-flight instrument"],
  "stirap-courier": ["stirap-courier/", "Quantum Courier: a game of STIRAP"],
  universe: ["universe/", "Build your own universe"],
  "topological-conveyor": ["topological-conveyor/", "Topological conveyor: a game of Thouless pumping"],
  hofstadter: ["hofstadter/", "Hofstadter butterfly"],
  "density-matrix": ["small-systems/#one-part-of-a-state", "One part of a state"],
  "number-states": ["quanta/#light-in-a-mode", "Light in a mode"],
  "quantum-fluid": ["quantum-fluid/", "A quantum fluid under control"],
  "standard-model": ["standard-model/", "Standard Model Feynman diagrams"],
  "superposed-bragg": ["atoms/#kicked-by-a-lattice", "Kicked by a lattice"],
  bragg: ["atoms/#kicked-by-a-lattice", "Kicked by a lattice"],
};
/** Labs that no part is about, with the one that comes closest. */
const near = {
  sandbox: ["evolution/#two-dimensions", "Two dimensions"],
  bowling: ["evolution/#two-dimensions", "Two dimensions"],
  golf: ["evolution/#two-dimensions", "Two dimensions"],
  catch: ["evolution/#a-potential-that-changes-in-time", "A potential that changes in time"],
  galton: ["interference/#a-record-of-the-path", "A record of the path"],
  sculptor: ["states/#hydrogen", "Hydrogen"],
  periodic: ["states/#hydrogen", "Hydrogen"],
  starlight: ["states/#hydrogen", "Hydrogen"],
  interferometer: ["atoms/#kicked-by-a-lattice", "Kicked by a lattice"],
  noughts: ["interference/", "Interference and entanglement"],
  scars: ["states/#walls-of-any-shape", "Walls of any shape"],
};
const all = { ...own, ...near };
export const guided = Object.keys(all);
/** `{ to, heading, near }` for a lab, by its name. */
export const guideOf = (name) => all[name] && { to: all[name][0], heading: all[name][1], near: Object.hasOwn(near, name) };
