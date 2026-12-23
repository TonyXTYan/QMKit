#!/usr/bin/env bash
# Builds the whole site, as it stands at tonyxtyan.github.io/QMKit/, into a folder that any static host can serve. Needs Node 18 or later.
#     tools/build_site.sh OUT        OUT/demo/ is the demos, OUT/demos/ sends their old links on, OUT/ itself opens demo/, and OUT/docs/ is
#                                    the documentation
# To look at it:
#     tools/build_site.sh /tmp/site && python3 -m http.server -d /tmp/site
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
out="${1:?usage: tools/build_site.sh OUT}"
"$root/tools/build_gallery.sh" "$out/demo" "$out/demos"
cat > "$out/index.html" <<'HTML'
<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>QMKit</title>
<link rel="canonical" href="demo/">
<meta http-equiv="refresh" content="0;url=demo/">
</head>
<body><p><a href="demo/">QMKit demos</a></p></body>
</html>
HTML
# Read by tonyxtyan.github.io/previews/, which lists every site of the account.
sha="$(git -C "$root" rev-parse --short=7 HEAD 2>/dev/null || true)"
printf '{\n  "schema": 1,\n  "site": "QMKit",\n  "visibility": "public",\n  "previews": [\n    { "path": "demo/", "label": "Demo gallery", "branch": "main"%s }\n  ]\n}\n' \
  "${sha:+, \"sha\": \"$sha\"}" > "$out/previews.json"
"$root/tools/build_docs.sh" "$out/docs"
