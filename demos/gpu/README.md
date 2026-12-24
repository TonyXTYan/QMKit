# What the graphics card is worth

The page [CPU and GPU benchmark](https://tonyxtyan.github.io/QMKit/demo/gpu/) times six ways of taking the steps of a 2D wave on your own device, and says how far each is from the right answer. It ends in a report to copy and a file to save, and sends nothing. Without the site, make the WebAssembly, serve the repository at its root, and open `http://localhost:8000/demos/gpu/`:

```sh
tools/build_wasm.sh demos/gpu/wasm && python3 -m http.server
```

| On the page | Where | Precision | What it is |
|---|---|---|---|
| JavaScript | processor | double | `js/qmkit.js`, which the demos start with |
| Rust, library | processor | double | `rust/qmkit-wasm`, in WebAssembly, which hands the wave over at every call |
| Rust, kept | processor | double | `rust/qmkit-stepper`, the same Rust code holding its wave between calls |
| Rust, kept, SIMD | processor | double | the same, with `rustfft`'s SIMD transforms |
| WebGL 2 | graphics card | single | [`webgl.js`](webgl.js), fragment shaders, for this page alone |
| WebGPU | graphics card | single | [`js/qmkit-webgpu.js`](../../js/qmkit-webgpu.js), compute shaders |

## Choosing what to run

*Choose what to run* has the ways, the demos, the sizes of the grid, the steps to a picture and how carefully to time. The address of the page keeps the choice, so a link opens the same benchmark on another device:

| In the address | What it can be |
|---|---|
| `backends` | `js`, `wasm`, `kept`, `simd`, `webgl`, `webgpu`. `js` always runs, because the others are held against it |
| `demos` | `slit`, `ab`, `fluid`, or `none` |
| `sizes` | `64`, `128`, `256`, `512`, `1024`, `2048`, or `none` |
| `others` | `no` leaves out the calculations of the other demos |
| `steps` | the steps to a picture, from 1 to 50. The demos take 2 |
| `care` | `quick`, `usual` or `careful` |

For example, `?backends=js,webgpu&demos=fluid&sizes=512,1024&others=no&care=careful`. What the address leaves out is as usual, and so is what it gets wrong.

A saved run is a JSON file with every sample. Under *Compare with a saved run* its times stand below those of the present run, for two browsers, two devices or two versions. A time is found again only for the same size, demo and number of steps. What the two were made on is for the reader to mind: the page says where the file is from.

## What is timed

[`bench.js`](bench.js) times each in a long run, and picture by picture as a demo does: two steps unless chosen otherwise, and the wave back in the page. The two can give a different order, because handing the wave over costs time too. For the graphics card there is also a picture that is drawn there and never comes back. A new way is an entry in [`backends.js`](backends.js) and its name in the list of [`choice.js`](choice.js), which has the choice, the address and the file.

The other demos do other work, and [`kernels.js`](kernels.js) has eight of their calculations at the sizes they use, in JavaScript and Rust. They were picked by timing every call that the demos make to the library, at the start and while playing. A build of the whole library with SIMD was no faster at them, so it is not on the page.

The third demo is the quantum fluid's opening scene: two steps with `g`, and a look of its loop between pictures, by [`fluid`](../../spec/api.md#fluid) of each version. WebGL 2 has no version of it.

Left out: Rust in several threads, because the memory they share needs the headers of a cross-origin isolated page, which GitHub Pages does not send; `wgpu`, which ends in the same WebGPU; and Python and native Rust, which do not run in a page and are in [`benchmarks/solver`](../../benchmarks/solver/README.md).

Its card in the grid shows a double slit on 1024 × 1024 points, over 48 × 60 units, at $k = 9$ and $dt = 0.0025$, taken with the same stepper and drawn from above.

## Speed of WebGPU

From an earlier version of the page, which had JavaScript and WebGPU alone. One Mac with an Apple GPU, 23 December 2026, in milliseconds. A frame is two steps, with $\psi$ copied back so that a page can draw it.

| Chrome 159 | Step, JavaScript | Step, GPU | Ratio | Frame, JavaScript | Frame, GPU | Ratio |
|---|---|---|---|---|---|---|
| 128 × 128 | 0.305 | 0.00898 | 34 | 0.61 | 0.233 | 2.6 |
| 256 × 256 | 1.28 | 0.0126 | 102 | 2.56 | 0.281 | 9.1 |
| 512 × 512 | 6.06 | 0.0334 | 181 | 12.1 | 0.531 | 23 |
| 1024 × 1024 | 28.6 | 0.129 | 222 | 57.2 | 1.44 | 40 |
| 2048 × 2048 | 178 | 0.677 | 263 | 356 | 5.22 | 68 |

| Safari 27.3 | Step, JavaScript | Step, GPU | Ratio | Frame, JavaScript | Frame, GPU | Ratio |
|---|---|---|---|---|---|---|
| 128 × 128 | 0.204 | 0.00999 | 20 | 0.408 | 0.239 | 1.7 |
| 256 × 256 | 0.907 | 0.0144 | 63 | 1.81 | 0.31 | 5.9 |
| 512 × 512 | 4.69 | 0.0416 | 113 | 9.38 | 0.917 | 10 |
| 1024 × 1024 | 20.3 | 0.149 | 136 | 40.6 | 3.27 | 12 |
| 2048 × 2048 | 143 | 0.712 | 201 | 286 | 19.5 | 15 |

At 60 pictures a second a frame has 16.7 ms. JavaScript fills most of that at 512 × 512. The GPU does 2048 × 2048 in time in Chrome, and 1024 × 1024 in Safari, which copies more slowly. Most of a GPU frame is that copy: at 1024 × 1024 in Chrome, all but 0.26 ms. Drawing from the stepper's `wave` buffer saves it.

## C++ beside Rust

Would C or C++ be faster? The step of the quantum fluid was written again in C++, line for line like `evolve2d.rs`, with three libraries for its transforms. They end with the same numbers to all twelve digits printed. Milliseconds a step, the middle of nine goes, on a cloud computer with
an Intel Xeon at 2.3 GHz, 24 December 2026, GCC 13.3 with `-O3 -march=native`, Rust with the settings of this repository:

| One thread | 256 × 256 | 512 × 512 | 1024 × 1024 |
|---|---|---|---|
| Rust, `rustfft` | 1.40 | 6.8 | 37 |
| C++, PFFFT | 1.53 | 6.7 | 35 |
| C++, FFTW | 1.65 | 6.9 | 36 |
| C++, PocketFFT | 1.94 | 8.7 | 44 |
| C++, PFFFT, four threads | 0.69 | 2.3 | 15 |

As WebAssembly in Node 22, which has Chrome's engine:

| | 256 × 256 | 512 × 512 |
|---|---|---|
| Rust, kept, SIMD | 2.6 | 12.6 |
| C++, PFFFT, SIMD | 2.2 to 2.5 | 10 to 11.5 |
| Rust, kept | 3.3 to 3.7 | 16 |
| C++, PocketFFT | 2.6 to 2.9 | 12 |
| JavaScript | 4.7 to 5.1 | 25 |

Both languages go through the same compiler, LLVM, and most of the time goes into the transforms, so what is left is which library does those. It is up to a fifth, in a browser only. A graphics card gives a factor of ten and more, and threads two to three, in either language. So there is no
version in C or C++.

## Accuracy

Two demos from start to end, 920 steps on 256 × 256 points, against `js/qmkit.js` in double precision. Chrome and Safari gave the same figures on that Mac.

| | Wave, against its peak | Clicks, against theirs | Probability gained or lost |
|---|---|---|---|
| Double slit | 9.2e-6 | 1.1e-6 | -3.0e-7 |
| Aharonov–Bohm | 1.2e-5 | 1.4e-6 | 6.6e-8 |

Halving the time step moves the double slit's wave by 5e-3.

The phases go to the GPU in two parts, and the shader multiplies by them with `fma`. A trial version that wrote the same sum as plain products lost 6.6e-5 of the probability on this Mac and was 5.5e-5 off, though it did as well as the present one on a software driver. Metal's compiler probably merged the two parts.

## Why WebGPU

Whatever language a page's GPU code starts in, it ends in WebGPU, or in WebGL 2, which has no compute shaders. Looked up in December 2026:

| | Double precision | FFT | Upkeep |
|---|---|---|---|
| WebGPU from JavaScript, as here | none | about 70 lines | no dependency |
| Rust with `wgpu` | none in a browser | the same shader, or the crate `wgsl-fft` (0.5) | one host for browser and desktop, a larger download |
| Rust with CubeCL | none in a browser | `cubek-fft`, in pre-release | calls itself alpha |
| `jax-js` | not on the GPU | yes | young (0.1), and a general engine |

WGSL has [no 64-bit floats](https://github.com/gpuweb/gpuweb/issues/2805), and work on them had not begun when last read. WebGPU is on by default in Chrome and Edge 113 on Windows and Mac, 121 on Android and 144 on Linux with Intel graphics (147 with NVIDIA), in Safari 26, and in Firefox 141 on Windows and 147 on Mac ([status](https://github.com/gpuweb/gpuweb/wiki/Implementation-Status), as of 2 October 2026).
