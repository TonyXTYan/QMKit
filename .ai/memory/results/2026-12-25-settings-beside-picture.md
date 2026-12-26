---
date: 2026-12-25
status: settled
---
A lab's settings stand beside its picture, and can also move to a window of their own.

- Tony asked for both, so that nobody has to scroll away from the thing that a setting changes.
- On a wide screen the picture is on the left and the settings scroll on the right. On a phone the picture is on top and the settings scroll under it. "Pop out" moves the settings to a second window that still drives the picture.
- He also agreed to a test that takes every setting of every lab to both its ends: each has to change something that can be seen, and no number may be lost. It is `tests/js/sliders.test.mjs`, the part `settings` of `tools/check_all.sh`. It runs in Node, because the checks on GitHub use no browser.
- The row of tabs above a lab scrolls sideways on purpose. He preferred that to a row that wraps (22 December).
