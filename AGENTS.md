# Working on QMKit

For AI agents, and for anyone new to the code. The [README](README.md) says what QMKit is and [what is where](README.md#what-is-where). To *use* the library, read
[`docs/start.md`](docs/start.md) and [`spec/api.md`](spec/api.md) instead, or [`llms.txt`](https://tonyxtyan.github.io/QMKit/llms.txt), which lists the documentation.

## Before you change something

- **One API, five implementations.** `spec/api.md` describes them all and wins where they differ. A function of the library exists in `python/qmkit/`,
  `js/qmkit.js`, `rust/qmkit-core/` (with its bindings `qmkit-wasm` and `qmkit-py`), `julia/` and `wolfram/`, and all have to give the values in `oracle/oracle.csv`, which
  `oracle/generate.py` works out by other means. [`docs/tracks.md`](docs/tracks.md) says how names carry over.
- **Signs, factors and geometry** are fixed in [`spec/conventions.md`](spec/conventions.md). Arguments are plain numbers, `m` and `hbar` are 1 unless given, and nothing reads a global setting.
- **Wolfram is an extra.** Everything builds, runs and passes its tests without it. What only Wolfram gives has to be named as such: [`wolfram/README.md`](wolfram/README.md).
- **`dist/` is made** from `js/` and `demos/` by `node tools/bundle.mjs`. Run it after a change to either, and commit both.
- **Addresses are public.** `lab/<name>/`, `embed/<name>/?setting=…`, `docs/<page>/` and the names of labs and settings are used on other pages and slides, so they stay.
  Labs were at `demo/<name>/` until January 2027. The build still writes a page there for each, which goes on to the new address with its settings. Link to `lab/`.
  `tests/docs/public-names.json` keeps the list.
- **Big files stay off `main`.** Thumbnails, clips, the live film and the results of long runs, such as the lattice QCD ones, go on the branch
  [`assets-only`](https://github.com/TonyXTYan/QMKit/tree/assets-only), which has a root of its own, and `assets-only.lock` names the commit of it that the site takes.
  [`docs/demos.md`](docs/demos.md#writing-a-lab) has the steps for a thumbnail. Results go in a folder there for each run, `<topic>/<run>/`, with a report, checksums and how to reproduce them, and a line in that
  branch's README. Raw measurements too big for that get a branch of their own, `assets-<topic>-<run>`. `main` keeps the code, the reference values that tests read, and a link to the results. Only ever add
  commits to these branches: never merge them into `main` or rewrite them.
- **`main` is live.** Every push to it publishes the site at once, whatever the tests say. Work on a branch and open a pull request.

## Labs

What the site shows are **labs**. In code and file names each is still a `demo`, its first name, because other projects use those. So write "lab" in whatever a person reads
on a page, in the guides or in a message, and leave `demos/`, `define(demo)` and `qmkit-demos.js` as they are. For a room with instruments, write "laboratory".

One file in `demos/`, called by its name, and a line in each list of `demos/all.js`. Its page follows from that, with a link to the documentation, for which `tools/guides.mjs` needs a line.
[`docs/demos.md`](docs/demos.md#writing-a-lab) is the guide, with the rules that keep a lab usable elsewhere: chance only from `random`, the library only by way of `kit/qm.js`, colours only from the theme.
What two labs share goes in `demos/parts/`, and drawing in `demos/kit/`.

The bar over a lab, the list of labs with its search, the related labs and the row of kits are the same in every kit. They are in `tools/pages/`, a copy from the branch
`labs-shared` of TonyXTYan.github.io: change them there, and take the new commit with `node tools/pages/take.mjs`. What QMKit says about itself is in [`kit.json`](kit.json), and in no other place: a new lab gets its
title, area, level, tags and related labs there. The page of all kits, https://tonyxtyan.github.io/PhysicsKits/, takes `kit.json` and the thumbnails from `main` whenever it is built.

A lab of the kind `research` is on a question from the research literature that has no ready formula, in real units. It names its `model` and what that leaves out, and its notes say what it was
checked against and where it stops being right. A picture of an idea is not one, however new the idea is.

## Documentation

`docs/*.md`, `spec/*.md` and the READMEs of `julia/` and `wolfram/` are the source of the pages, listed in reading order in `CONTENTS` in `tools/docs/build.mjs`. The build writes a page for people
and the same Markdown for programs. `docs/notes/` is for plans, and is not published.

- LaTeX goes between `$…$`, or `` $`…`$ `` if it has a backslash before a sign, and in blocks marked `math`. The build stops at what GitHub would show wrongly, and says what to write.
- A value in a comment behind a line of an example is checked: the tests run every example. Beside each Python example in the guides stand its Julia and Wolfram versions.
- Say what is computed, what is assumed and where a model stops.

## Checks

```sh
tools/check_all.sh                  # everything: a quarter of an hour
tools/check_all.sh demos            # one part: library, demos, settings, pulses, julia, wolfram or reference
node tests/js/demos/golf.test.mjs   # one file; tests/js/demos/ has those of single demos and of demos/parts/
node tests/js/library.test.mjs      # js/qmkit.js against the reference values
tools/build_site.sh /tmp/site && python3 -m http.server -d /tmp/site
```

The top of `tools/check_all.sh` says what each part needs. On GitHub every pull request runs all of them but `wolfram`.
When changes touch `demos/parts/feynman.js`, `collisions.js` or `handoff.js`, also run the optional independent Standard Model comparisons described in
[`docs/notes/standard-model-validation.md`](docs/notes/standard-model-validation.md) where the external programs are installed. Report unavailable tools explicitly; generating files is not running an independent comparison.

## Records

`.ai/` holds the agents' records. What users or contributors need goes in `docs/`, and the design and its reasons stay in [`docs/notes/design.md`](docs/notes/design.md).

- **Start** with [`.ai/memory/MEMORY.md`](.ai/memory/MEMORY.md), the index, and open only the files that the task needs.
- **Settled decisions** go in `.ai/memory/results/<yyyy-mm-dd>-<topic>.md`: front matter with `date` and `status: settled`, a one-line summary, then the decision and its reason. Record one only when
  Tony asks for it or accepts it, and add its line to the index.
- **Open ones**, built or not, go in `.ai/memory/project_<topic>.md` until he decides.
- **Superseded ones** move to `.ai/memory/deprecated/`, with `> DEPRECATED <yyyy-mm-dd>: superseded by results/<new-file>.md — <reason>` at the top. Never delete them.
- **Session notes** worth keeping go in `.ai/sessions/<yyyy-mm-dd>-<tool>-<topic>/`.
- **All of it is public.** Name no private repository or project, no path on anyone's computer and no unpublished data, in notes and in commit messages.

Write all text, comments and records in British English.
