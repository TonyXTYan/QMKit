---
date: 2026-12-26
status: settled
---
The views of the Standard Model lab stand on three shelves: Build, Explore and Reference.

- **Build** has the sandbox and the levels, **Explore** the processes, the loops, the protons and the mirror, **Reference** the vertices and the particles.
- Seven tabs in one row were confusing and seemed to overlap. The values of the setting `view` did not change, so every address goes on working.
- One colour scheme is on at a time, because two of them would want the same lines. Each is shown by a small diagram, and not in a list that opens.
- The classics of the textbooks are both presets of the sandbox and levels 11 to 20.
- In the mirror the switch for the hand sets the spin along the flight (helicity), in the table of particles the half of the field that a force meets (chirality). The guide says so, because with mass they differ.
- The sandbox writes a reaction as a file for MadGraph5_aMC@NLO and for FeynCalc with FeynArts, with the lab's numbers. Those programs have one set of strengths for all vertices, so the file and the number beside it use that set, and not the measured angle that the lab's page has for fermions.
- MadGraph takes its strong coupling from a table for protons, even with none there, unless `pdlabel` is `none`. And `eta_max_pdg` does nothing for what weighs nothing: `etaj` and `etaa` do.
