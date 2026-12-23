# What the graphics card is worth

The page [GPU check](https://tonyxtyan.github.io/QMKit/demo/gpu/) times [`js/qmkit-webgpu.js`](../../js/qmkit-webgpu.js) against `js/qmkit.js` on your own machine, and compares the results of two demos. Without the site: serve the repository with `python3 -m http.server` at its root and open `http://localhost:8000/demos/gpu/`.

Its card in the grid shows a double slit on 1024 × 1024 points, over 48 × 60 units, at k = 9 and dt = 0.0025, taken with the same stepper and drawn from above.

## Speed

One Mac with an Apple GPU, 23 December 2026, in milliseconds. A frame is two steps, with ψ copied back so that a page can draw it.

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
