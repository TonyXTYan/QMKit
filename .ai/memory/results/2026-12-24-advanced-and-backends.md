---
date: 2026-12-24
status: settled
---
Every lab has an Advanced part, and nearly every lab that uses the library can switch what works it out.

- Tony asked for advanced settings in every lab, and then for a switch between backends there that suits itself to the reader's device.
- An advanced setting is an ordinary one marked `advanced: true`, so an address, a slide or other code can pass it by name. A new one starts at the value that leaves the lab as it was.
- `backend: "auto"` decides by timing and not by the name of the device. A view that is given a seed runs in JavaScript on the usual grid, because a seed has to give the same run everywhere.
- Labs that do without the library stay on JavaScript.
- Details: [advanced settings](../../../docs/demos.md#advanced-settings) and [what works a lab out](../../../docs/demos.md#what-works-a-lab-out).
