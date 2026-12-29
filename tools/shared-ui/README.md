# Native presentation adapter

The native Pages builder remains authoritative for lab names, model engines,
settings, embeds, documentation and routes. The shared presentation adapter
generates a single catalogue and modern/academic workbenches after that
builder runs. The original gallery and each adapted lab have an unmodified
native fallback; specialist optics desks, the benchmark, XR and embeds remain
native. No scientific model or bundle is changed.

- `labs-shared.lock` identifies an immutable upstream presentation revision;
  `core-manifest.json` lists its file hashes. The native build verifies the
  vendored bytes offline before publishing. Kit-specific files coexist with
  this core and are not represented as upstream-identical.
- `registry.json` records reviewed native lab adapters, current model roles
  and exact source excerpts. If source lines change, the catalogue omits
  outdated evidence rather than linking an unrelated example. Unknown labs
  use their native layout until their adapter is reviewed.
- `related.json` contains real kit-local routes only. New related links must
  resolve to existing public labs.
- `docs-reader.mjs` adapts the native Markdown compiler's output, retains the
  article and its MathML, and builds a revision/hash manifest and heading
  search from the actual source. The original Markdown remains authoritative.
- `native-toolbars.mjs` moves actual native toolbar DOM, not copies, into
  normal layout for narrow or short screens; canvas coordinates and the
  original event handlers remain unchanged.

Run `tools/check_all.sh demos` and build with `tools/build_site.sh PATH`.
Check the resulting **native** site, not a copied preview, on desktop and
320/390 px viewports, at both ordinary and 160% text sizes, with Academic,
Modern, system/light/dark/high-contrast and reduced motion. Exercise View,
Export, docking, exact values, navigation, native fallback, embeds and
specialist desks before merging. Browser and physical-device checks require
a real browser; a successful static build alone is not visual certification.
