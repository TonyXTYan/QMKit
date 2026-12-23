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

## Accuracy

Against `js/qmkit.js` in double precision, over whole runs of two demos. Errors are the largest anywhere, as a share of the peak.

| Run | ψ | Clicks | Total probability | Halving `dt` moves ψ by |
|---|---|---|---|---|
| Double slit, 256 × 256, 920 steps | 8.7e-6 | 9.6e-7 | 1.9e-8 | 5.2e-3 |
| Tunnelling, 512 × 128, 991 steps | 2.5e-6 | 1.5e-6 | -4.1e-7 | 5.1e-3 |
| Closed box, 128 × 128, 10 000 steps | 5.7e-6 | | 7.4e-7 | |

Single precision costs several hundred times less than the time step does.

That took one trick. With each phase stored as the nearest 32-bit float, $|e^{i\varphi}|$ misses 1 by the same few parts in $10^8$ at every step, and the errors add up: the closed box loses 1.7e-3 of its probability in 10 000 steps, and ψ is off by 8.9e-4. Stored in two parts, a coarse one of 12 bits and the rest, the phase is right to about $2^{-36}$ and what is left has no preferred sign. It costs four multiplications and four additions for each phase.

Measured with Dawn, the WebGPU of Chrome, on a software Vulkan driver. A GPU's shader compiler may rearrange the sums, so the page checks the double slit again on the GPU it runs on.

## Speed

Not measured on a real GPU yet: that is what the page is for.
