"""Makes demos/fonts/physics-kits-math.woff2 from Latin Modern Math: python3 tools/font.py latinmodern-math.otf

Needs fonttools and brotli. demos/fonts/README.md says what it changes and why.
"""

import sys
from pathlib import Path

from fontTools import subset

NAME = "Physics Kits Math"
OUT = Path(__file__).resolve().parent.parent / "demos/fonts/physics-kits-math.woff2"

signs = set(range(0x20, 0x7F)) | set(map(ord, "\u00a0°±µ·×÷ıȷ–‖†…′″\u2009\u200aℎℏℓ←↑→↓↔⇒∀∂∃∇∈∏∑−∓√∝∞∫∮∼≈≠≡≤≥≪≫⊕⊗⊥⋅⋯⟨⟩\u0302\u0303\u0304\u0305\u0307\u0308\u20d7ˆ˜¯˙¨ϑϕϵℒℳ𝒟𝒥𝒩𝒪"))
signs |= set(range(0x391, 0x3CA))  # Greek
signs |= set(range(0x1D400, 0x1D468))  # bold and italic letters
signs |= set(range(0x1D6E4, 0x1D71C))  # italic Greek

options = subset.Options(flavor="woff2", layout_features=["kern"], name_IDs=["*"], notdef_outline=True, hinting=False, drop_tables=["FFTM"])
font = subset.load_font(sys.argv[1], options)
maker = subset.Subsetter(options)
maker.populate(unicodes=signs & set(font.getBestCmap()))
maker.subset(font)

# The tallest brackets set the height of a line in the original.
line, windows = font["hhea"], font["OS/2"]
line.ascent = windows.sTypoAscender = windows.usWinAscent = 890
line.descent = windows.sTypoDescender = -290
windows.usWinDescent = 290
line.lineGap = windows.sTypoLineGap = 0

# LaTeX hangs an index from the foot of what is before it only where that is no single letter. Browsers do so always, which put the index of φ far below that of ω.
font["MATH"].table.MathConstants.SubscriptBaselineDropMin.Value = 40

for it in font["name"].names:
    if it.nameID in (1, 4, 16):
        it.string = NAME
    elif it.nameID == 3:
        it.string = f"{NAME}, a part of Latin Modern Math 1.959"
    elif it.nameID == 6:
        it.string = "PhysicsKitsMath-Regular"
cff = font["CFF "].cff
cff.fontNames = ["PhysicsKitsMath-Regular"]
cff.topDictIndex[0].FullName = cff.topDictIndex[0].FamilyName = NAME

subset.save_font(font, str(OUT), options)
print(f"{OUT.name}: {OUT.stat().st_size} bytes")
