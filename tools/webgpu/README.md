# What the graphics card is worth

A page that times [`js/qmkit-webgpu.js`](../../js/qmkit-webgpu.js) against `js/qmkit.js` on your own machine, and compares the results of two demos. Serve the repository with `python3 -m http.server` at its root and open `http://localhost:8000/tools/webgpu/`. It is not on the site.

## Speed

One Mac with an Apple GPU, 23 December 2026, in milliseconds. A frame is two steps, with ψ copied back so that a page can draw it.

| Chrome 159 | Step, JavaScript | Step, GPU | Ratio | Frame, JavaScript | Frame, GPU | Ratio |
|---|---|---|---|---|---|---|
| 128 × 128 | 0.299 | 0.00976 | 31 | 0.60 | 0.246 | 2.4 |
| 256 × 256 | 1.22 | 0.0130 | 94 | 2.44 | 0.293 | 8.3 |
| 512 × 512 | 5.78 | 0.0354 | 163 | 11.6 | 0.589 | 20 |
| 1024 × 1024 | 26.0 | 0.140 | 186 | 52 | 1.78 | 29 |
| 2048 × 2048 | 164 | 0.782 | 210 | 328 | 6.98 | 47 |

| Safari 27.3 | Step, JavaScript | Step, GPU | Ratio | Frame, JavaScript | Frame, GPU | Ratio |
|---|---|---|---|---|---|---|
| 128 × 128 | 0.245 | 0.0108 | 23 | 0.49 | 0.243 | 2.0 |
| 256 × 256 | 1.01 | 0.0158 | 64 | 2.02 | 0.348 | 5.8 |
| 512 × 512 | 4.83 | 0.0435 | 111 | 9.7 | 0.936 | 10 |
| 1024 × 1024 | 23.4 | 0.167 | 140 | 47 | 3.65 | 13 |
| 2048 × 2048 | 157 | 0.914 | 172 | 314 | 16.3 | 19 |

These were taken with a trial version, whose shaders differ from the present ones in how they multiply by a phase.

At 60 pictures a second a frame has 16.7 ms. JavaScript fills that at about 512 × 512, and the GPU at about 2048 × 2048. Most of a GPU frame is the copy: at 1024 × 1024 in Chrome, all but 0.28 ms. Drawing from the stepper's `wave` buffer saves it.

## Why WebGPU

Whatever language a page's GPU code starts in, it ends in WebGPU, or in WebGL 2, which has no compute shaders. Looked up in December 2026:

| | Double precision | FFT | Upkeep |
|---|---|---|---|
| WebGPU from JavaScript, as here | none | about 70 lines | no dependency |
| Rust with `wgpu` | none in a browser | the same shader, or the crate `wgsl-fft` (0.5) | one host for browser and desktop, a larger download |
| Rust with CubeCL | none in a browser | `cubek-fft`, in pre-release | calls itself alpha |
| `jax-js` | not on the GPU | yes | young (0.1), and a general engine |

WGSL has [no 64-bit floats](https://github.com/gpuweb/gpuweb/issues/2805), and work on them had not begun when last read. WebGPU is on by default in Chrome and Edge 113 on Windows and Mac, 121 on Android and 144 on Linux with Intel graphics (147 with NVIDIA), in Safari 26, and in Firefox 141 on Windows and 147 on Mac ([status](https://github.com/gpuweb/gpuweb/wiki/Implementation-Status), as of 2 October 2026).
