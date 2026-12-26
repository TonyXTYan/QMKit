# One benchmark for every language

[`tools/bench.py`](../../tools/bench.py) times the same work in every implementation that a machine has, checks that they give the same answers, and compares runs.

```sh
tools/bench.py list                                       # the tracks that can run here, and the cases
tools/bench.py run --quick                                # a first look, in less than a minute
tools/bench.py run --out before.json                      # all of it, about four minutes
tools/bench.py run --tracks rust,julia --cases fluid      # some of it
tools/bench.py run --cases none --case "free2d n=512 dt=0.01 steps=20"   # a case of your own
tools/bench.py compare before.json after.json             # what became slower or faster
```

`run` prints a table, and `--out` keeps every sample. It ends with 1 if the tracks do not agree. `tools/bench.py run --help` has the rest.

## What is timed

[`cases.txt`](cases.txt) is the only list of cases. The runners in this folder read it, one for each language, and give back samples and a few numbers of the answer.

| Case | What one call does |
|---|---|
| `free1d`, `harmonic1d`, `free2d` | split steps, against a packet or a state that is known by formula |
| `eigen1d`, `eigen2d` | the lowest levels of a box |
| `barrier` | a barrier met at 120 energies, one call each |
| `bragg` | one square Bragg pulse |
| `fluid` | Gross–Pitaevskii steps of a fluid with 48 vortices |
| `spectra` | the energy spectra of that fluid after its steps |
| `scars` | the states of a billiard, which only the lab in JavaScript has |

A call is one of the public API, with the stepper or solver that it needs made inside. WebGPU is the exception: its stepper is made once, before the clock starts, and each call hands a wave over and gets it back. It has `free2d` and `fluid` only.

## How

- **A sample** is as many calls as last 20 ms, so that short ones are not lost in the clock.
- **A round** starts every track once and takes 5 samples after warming up. There are 3 rounds, one track after the other in each, so that whatever else the machine does falls on all of them.
- **One thread** everywhere, as far as a language lets itself be told. Wolfram is told by its own option and by the environment.
- **Answers** are held against those of the first track. They may differ by $10^{-9}$ in double precision and $10^{-5}$ in single: by themselves if they are below 1, and as a share above.
- **A time** is the median of the best round, because what else the machine does only ever adds to it.
- **`compare`** calls something slower or faster if its time moved by more than 15% and no round of the one run reached into the rounds of the other. On an Apple M5 Max in ordinary use this found nothing between two equal runs one after the other, and up to 6 of 197 times between runs some minutes apart, nearly all of them Wolfram's. It found all 12 of 12 that were made to take 25% longer. So run something again before you believe a small change. Runs of two machines, or timed in two ways, get a warning.

The numbers say how long these cases take on that machine, and no more. Another size or another machine can turn the order around.

## What it needs

Each track needs what it always needs, and one that cannot run is left out, with the reason. `bench.py` itself takes Python 3.10 and no packages.

| Track | Needs |
|---|---|
| `python` | a Python with NumPy: the one that runs `bench.py`, or `PYTHON` |
| `js` | Node |
| `wasm` | Node, and the pinned Rust with its `wasm32` target |
| `webgpu` | the npm package `webgpu`, and `WEBGPU_MODULE` for the way to its `index.js` |
| `rust` | the pinned Rust |
| `rust-python` | a Python that has `qmkit_rs`: the same as for `python`, or `QMKIT_RS_PYTHON` |
| `julia` | Julia |
| `wolfram` | a `wolframscript` with a licence |

```sh
python3 -m venv .venv && .venv/bin/pip install numpy maturin
(cd rust/qmkit-py && VIRTUAL_ENV=../../.venv ../../.venv/bin/maturin develop --release --locked)
npm install --prefix ~/.cache/qmkit-gpu webgpu
WEBGPU_MODULE=~/.cache/qmkit-gpu/node_modules/webgpu/index.js .venv/bin/python tools/bench.py run
```

## Files of a run

`--out` writes one JSON file, `"schema": 3`: `machine`, `policy`, and for each of `tracks` its `rows`. A row has `case`, the line of `cases.txt`, `samples_ms`, a list for each round, and `checks`, the check values for every round. The first round remains in `check` for older readers. Older schema 3 runs with only `check` cannot establish agreement in later rounds.
`tools/bench.py show` prints any of them.

The runs in [`results/`](results/RESULTS.md) and [`results/m5-max/`](results/m5-max/RESULTS.md) are from before this tool. Their cases have other names, and in them a short call was a sample by itself, so what they say below a millisecond is not worth much.

How far the solvers are from independent references is the subject of [`../solver`](../solver/README.md), which `tools/bench.py accuracy` runs.
