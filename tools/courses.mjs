// Labs that go with a course. No menu has these labels: only a link does, as in ?filter=course_QM1. They are QMKit's own, and tools/pages.mjs gives them to the list of labs.
// A lab may be in more than one. A label goes with what a lab needs, one particle or several, and not with the level in tools/pages/labs.json.
export const COURSES = {
  // One particle at a time, solved without approximation.
  course_QM1: ["tunnelling", "double-slit", "carpet", "sandbox", "eigenstates", "fourier-flight", "galton", "bowling", "golf", "catch", "interpretations", "polarisers",
    "stern-gerlach", "bloch", "hydrogen", "sculptor", "xr/sculptor", "periodic", "starlight"],
  // Several particles, density matrices, symmetry, paths and approximations.
  course_QM2: ["path-integral", "aharonov-bohm", "interpretations", "zeno", "quantum-measurement", "epr", "bell", "xr/bell", "eraser", "collapse", "decoherence", "qubit-decoherence", "density-matrix",
    "teleportation", "stirap-courier", "cat", "jaynes-cummings", "number-states", "hong-ou-mandel", "condensate", "xr/condensate", "fermi-sea", "hanbury-brown-twiss",
    "quantum-fluid", "bloch-oscillations", "noether", "perturbation"],
};
/** The labels of each lab, by its name in the list. */
export const labels = {};
for (const [label, names] of Object.entries(COURSES)) for (const name of names) (labels[name] ??= []).push(label);
