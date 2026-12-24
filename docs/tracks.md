# Implementations

QMKit is built twice, on purpose. One track is Python with a JavaScript module beside it. The other is one Rust core that also runs in the browser and in Python. Which of them goes on alone is open, and will be decided once both have done enough real work to compare. Until then every feature is in both, and both have to pass the same tests. A Julia package and a Wolfram Language paclet stand beside the two, and are held to the same reference values.

## Ways to call the same functions

| | Track | Language | Needs | Get it |
|---|---|---|---|---|
| `qmkit` | Python | Python 3.10 or later | NumPy | `pip install`, from the repository |
| `qmkit.js` | Python | JavaScript, in a browser or Node 18 or later | nothing | copy one file, 200 kB |
| `qmkit-core` | Rust | Rust 1.85 or later | `rustfft` | a git dependency in `Cargo.toml` |
| `qmkit_wasm.js` | Rust | JavaScript | its `.wasm` file | build it, 870 kB |
| `qmkit_rs` | Rust | Python 3.9 or later | NumPy, and Rust to build it | `pip install`, from the repository |
| `QMKit` | Julia | Julia 1.10 or later | FFTW.jl, SpecialFunctions.jl | `Pkg.add`, from the repository |
| ``QMKit` `` | Wolfram | Mathematica or Wolfram Engine, tested on 15.0.1 | nothing | load the folder `wolfram/` |

**Which one to use.** In Python take `qmkit`, and in a page `qmkit.js`: they need no compiler, and `qmkit` lets you read and change the physics as plain Python. The demos start on `qmkit.js`, and go over to the Rust track or a graphics card [where that is faster](demos.md#what-works-a-demo-out). Take `qmkit-core` if your program is in Rust, the Julia package if it is in Julia, and the Wolfram paclet for formulas and notebooks. The other two are there so that the tracks can be compared, and work wherever their siblings do.

All of them have everything in the [API](../spec/api.md). The differences are small:

- `superpose` in the Rust track takes only its own three wells as a basis. In `qmkit` and `qmkit.js` it takes any object with `energy`, `psi` and `hbar`.
- `solve1d.eigen` in `qmkit` works out all the levels of a full matrix and returns those you asked for, so its time grows as $n^3$. The others find only the lowest ones. Up to a few hundred points you will not notice.
- In Rust, functions of a position mostly take one point where the other languages also take an array, and there are no default arguments.

## Rust

```toml
[dependencies]
qmkit-core = { git = "https://github.com/TonyXTYan/QMKit" }
```

```rust
use qmkit_core::{evolve1d, packets::FreeGaussian, scatter::Barrier, Grid, C64};

fn main() -> qmkit_core::Result<()> {
    let barrier = Barrier::new(6.0, 0.5, 1.0, 1.0)?; // V0, a, m, hbar
    println!("{:.4}", barrier.T(4.5)?); // 0.4393

    let grid = Grid::periodic(1024, 80.0, 0.0)?;
    let packet = FreeGaussian::new(1.0, -15.0, 3.0, 1.0, 1.0)?; // sigma0, x0, k0, m, hbar
    let start: Vec<C64> = grid.x.iter().map(|&x| packet.psi(x, 0.0)).collect();
    let v: Vec<f64> = grid.coverage(0.0, 0.5)?.iter().map(|c| 6.0 * c).collect();

    let psi = evolve1d::SplitStep::new(&grid, &v, 0.005, 1.0, 1.0, None)?.step(&start, 2000)?;
    let right: Vec<f64> = grid.x.iter().zip(&psi).map(|(&x, z)| if x > 0.5 { z.norm_sqr() } else { 0.0 }).collect();
    println!("{:.4}", grid.integrate(&right)?); // 0.4424
    Ok(())
}
```

Wrong input comes back as an `Error` that says what was wrong. The crate has no unsafe code.

## The Rust core from Python

pip builds it, so you need [rustup](https://rustup.rs). It fetches the compiler version that the repository names.

```sh
pip install "qmkit-rs @ git+https://github.com/TonyXTYan/QMKit#subdirectory=rust/qmkit-py"
```

```python
import qmkit_rs as qm

qm.scatter.barrier(V0=6, a=0.5).T(4.5)     # 0.4393
```

## The Rust core in a page

Build it in a copy of the repository:

```sh
cd rust
cargo build --release --locked --target wasm32-unknown-unknown -p qmkit-wasm
```

That writes `rust/target/wasm32-unknown-unknown/release/qmkit_wasm.wasm`. Put it beside [`qmkit_wasm.js`](../rust/qmkit-wasm/js/qmkit_wasm.js), and the rest is as with `qmkit.js`:

```js
import { load } from "./qmkit_wasm.js";

const bytes = await (await fetch("qmkit_wasm.wasm")).arrayBuffer();
const qm = load(bytes);
qm.scatter.barrier({ V0: 6, a: 0.5 }).T(4.5);    // 0.4393
```

The module and its loader belong together. The loader checks that they are of the same version and says so if not.

## Julia

```julia
using Pkg
Pkg.add(url = "https://github.com/TonyXTYan/QMKit", subdir = "julia")
```

```julia
import QMKit as qm

barrier = qm.Scatter.barrier(V0 = 6, a = 0.5)
qm.T(barrier, 4.5)                                       # 0.4393
qm.psi.(qm.Wells.infinite(L = 1), 1, 0:0.25:1)           # a dot for many places
```

What belongs to an object is a function that takes the object first, and settings are keyword arguments. [`julia/README.md`](../julia/README.md) has the rest, and what Julia adds: steps in place, single precision, and evolution on whatever kind of array the potential is.

## Wolfram Language

```wl
PacletDirectoryLoad["QMKit/wolfram"]; Needs["QMKit`"]

WellsInfinite[L]["energy", n]                  (* (n^2 Pi^2)/(2 L^2) *)
WellsInfinite[1.]["energy", 1]                 (* 4.9348 *)
ScatterBarrier[6, 1/2]["T", 6]                 (* 4/7 *)
```

A module and a function make one symbol, and what belongs to an object is asked for by its name in the API, as a string. Exact input gives an exact answer wherever there is a closed form. [`wolfram/README.md`](../wolfram/README.md) has the rest.

## What is planned

None of this can be called today. [`docs/design.md`](design.md) has the reasons and the order.

- **More dimensions and particles:** grids in any number of dimensions, and several particles with their own masses on the product of their grids.
- **Potentials as objects:** a lattice pulse with an envelope in time, and contact between a pair, added up in a Hamiltonian.
- **Units for cold atoms:** micrometres, milliseconds and atomic mass units.
- **Notation:** sets of symbols for different textbooks, for pages that show the results.

A quantum field theory kit may come much later, as a project of its own.
