# Where faults had hidden

An audit of the library and the labs, 23 and 24 December 2026. The fixes are in #34, #61 and #64, whose descriptions have every case. These are the kinds of fault that passed all tests of the time, for whoever checks new code:

- **A forgotten mass or ħ.** Most reference values had both at 1, so a formula without them passed. #34 put a 1 in place of each `m` and `hbar` in `qmkit.js`, 128 places in all: 25 of these mistakes passed every check, and none does now. Give a new function reference values at other masses and another ħ.
- **One answer where there are several.** `lindblad.steady` compared two starts, which happened to share a conserved quantity, and returned one of several steady states. Two starts that agree show nothing if both have the same symmetry.
- **Input taken for something else.** The bindings of the Rust track took a list where one number belongs, and answered another question. What is left over in the input is an error now.
- **A search that never ends.** A NaN in a potential kept `solve2d.eigen` running for ever. Try NaN, a wrong length and an empty list.
- **Words that contradict the figures.** About a dozen captions went by one setting and forgot another. Read a caption at both ends of every setting that it depends on.
- **What outlives a run.** The dots of an earlier run stayed on a 3D screen when the new run had as many, and one error froze a lab until the page was loaded again.
- **Far times.** An address with a very large `time` blocked a page or overflowed the stack. Long stretches have to be worked out in pieces.

The Lean proofs found another sort afterwards: rounding at the edge of a zone, and resonances narrower than a fixed step. [`lean/README.md`](../../../lean/README.md#what-turned-up) lists those.
