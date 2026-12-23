# QMKit's 2D stepper on WebGPU: a trial

Is it worth running QMKit's simulations on the graphics card, from a web page? This folder is a trial of the one routine that would gain most, `evolve2d.splitStep`. Nothing in `js/`, `demos/` or the site uses it.

- `stepper.js`: the stepper, with the arguments of `qm.evolve2d.splitStep` and a WebGPU device. No vector potential yet.
- `index.html`: a page that times it on your own machine against `js/qmkit.js`, and compares the results. Serve the repository (`python3 -m http.server` at its root) and open `http://localhost:8000/experiments/webgpu/`.
- `measure.mjs`: the accuracy figures below, in Node.

## Ways to reach the GPU from a page

Looked up in December 2026.

| | What it is | Double precision | FFT | Upkeep |
|---|---|---|---|---|
| WebGPU, shaders in WGSL | the browsers' own interface, called from JavaScript or TypeScript | none | write it, about 70 lines here | the shader is a second copy of the physics, with no dependency |
| Rust with `wgpu` | the same WebGPU from WebAssembly, and Metal, Vulkan or DirectX natively | none in a browser | write it, or the crate `wgsl-fft` (0.5) | the same WGSL, one host for the browser and the desktop, a larger download |
| Rust with CubeCL | shaders written in Rust, compiled to WGSL | none in a browser | `cubek-fft`, in pre-release | calls itself alpha, with breaking changes likely |
| `jax-js` | NumPy and JAX in JavaScript, on WebGPU | only on its CPU back ends | yes | young (0.1), and a general engine rather than a tuned stepper |
| WebGL 2 | the older graphics interface, which the demos draw with | none | by hand, in textures | runs nearly everywhere, with no compute shaders |

So the language makes little difference: in a browser they all end in WebGPU, and WGSL has no 64-bit floats. [The request for them](https://github.com/gpuweb/gpuweb/issues/2805) is years old, and work had not begun when last read.

WebGPU is on by default in Chrome and Edge 113 (Windows and Mac; 121 on Android; Linux from 144 for Intel and 147 for NVIDIA), Safari 26 (Mac, iPhone, iPad) and Firefox 141 on Windows and 147 on every Mac ([status](https://github.com/gpuweb/gpuweb/wiki/Implementation-Status), as of 2 October 2026).

## Speed

On an Apple GPU (`metal-3`, Chrome 159 on a Mac), in milliseconds. A frame is two steps, with ψ copied back so that a page can draw it.

| Grid | Step, JavaScript | Step, GPU | Ratio | Frame, JavaScript | Frame, GPU | Ratio |
|---|---|---|---|---|---|---|
| 128 × 128 | 0.299 | 0.00976 | 31 | 0.60 | 0.246 | 2.4 |
| 256 × 256 | 1.22 | 0.0130 | 94 | 2.44 | 0.293 | 8.3 |
| 512 × 512 | 5.78 | 0.0354 | 163 | 11.6 | 0.589 | 20 |
| 1024 × 1024 | 26.0 | 0.140 | 186 | 52 | 1.78 | 29 |
| 2048 × 2048 | 164 | 0.782 | 210 | 328 | 6.98 | 47 |

Safari 27.3 on the same Mac, in the same order:

| Grid | Step, JavaScript | Step, GPU | Ratio | Frame, JavaScript | Frame, GPU | Ratio |
|---|---|---|---|---|---|---|
| 128 × 128 | 0.245 | 0.0108 | 23 | 0.49 | 0.243 | 2.0 |
| 256 × 256 | 1.01 | 0.0158 | 64 | 2.02 | 0.348 | 5.8 |
| 512 × 512 | 4.83 | 0.0435 | 111 | 9.7 | 0.936 | 10 |
| 1024 × 1024 | 23.4 | 0.167 | 140 | 47 | 3.65 | 13 |
| 2048 × 2048 | 157 | 0.914 | 172 | 314 | 16.3 | 19 |

Most of a GPU frame is the copy, not the steps: at 1024 × 1024 in Chrome, all but 0.28 ms of the 1.78. Drawing straight from the GPU's own memory would save it. At 60 pictures a second a frame has 16.7 ms, so JavaScript stops at 512 × 512, and the GPU does 1024 × 1024 with ease even with the copy. At 2048 × 2048 Chrome has time to spare and Safari almost none.

## Accuracy

Against `js/qmkit.js` in double precision, over whole runs of two demos. Errors are the largest anywhere, as a share of the peak.

| Run | Where | ψ | Clicks | Total probability |
|---|---|---|---|---|
| Double slit, 256 × 256, 920 steps | software Vulkan | 1.0e-5 | 1.7e-6 | -7.1e-7 |
| Tunnelling, 512 × 128, 991 steps | software Vulkan | 2.5e-6 | 9.2e-7 | 7.4e-8 |
| Double slit, before the `fma` calls below | Apple GPU, Chrome and Safari alike | 5.5e-5 | 6.4e-5 | -6.6e-5 |

Halving the time step moves ψ by 5e-3 in both demos, so single precision costs about a hundredth of what the step does, or less.

With each phase stored as the nearest 32-bit float, $|e^{i\varphi}|$ misses 1 by the same few parts in $10^8$ at every step, and the errors add up: on software Vulkan the double slit loses 9.3e-5 of its probability, and a closed box 1.7e-3 in 10 000 steps. Stored in two parts, a coarse one of 12 bits and the rest, the phase is right to about $2^{-36}$ and what is left has no preferred sign.

Written as plain sums, that worked on software Vulkan and not on the Apple GPU, whose result is about that of phases in one float. The likely reason is that Metal's compiler factors $a c + a r$ into $a(c + r)$, which is one float again. The products are now `fma` calls. They have not been tried on an Apple GPU yet.
