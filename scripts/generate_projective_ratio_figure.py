"""Generate the multiplier and adjoint-weight SVG with the Python standard library.

Run python3 scripts/generate_projective_ratio_figure.py [optional-output.svg].
"""

from html import escape
from pathlib import Path
import sys


def render() -> str:
    ink, dim = "#142d43", "#465e72"
    blue, teal, rust = "#184c9f", "#066b60", "#973a22"
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1480 800" width="1480" height="800" role="img" aria-labelledby="title desc">',
        '<title id="title">Möbius multipliers and the five adjoint weights</title>',
        '<desc id="desc">The unit circle and positive real multipliers share only 1. '
        'The table records the weight of each matrix unit for the selected diagonal Cartan element.</desc>',
        '<rect width="1480" height="800" fill="#edf2f6"/>',
        '<g font-family="DejaVu Sans,Arial,sans-serif">',
    ]

    def box(x, y, w, h, color, radius=12):
        out.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{radius}" fill="{color}"/>')

    def text(x, y, value, size=20, color=ink, weight=400, anchor="start"):
        out.append(f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" font-weight="{weight}" text-anchor="{anchor}">{escape(str(value))}</text>')

    def middle(x, y, value, size=20, color=ink, weight=400):
        text(x, y, value, size, color, weight, "middle")

    for x in (32, 756):
        box(x, 32, 692, 736, "#ffffff", 20)
    text(66, 84, "A   /   PROJECTIVE ACTION", 17, teal, 700)
    text(66, 136, "Möbius multiplier classes", 34, ink, 700)
    text(66, 179, "Two fixed points are placed at 0 and ∞.", 21, dim)
    text(66, 211, "The action is u ↦ μu for μ ≠ 0.", 21, dim)
    box(62, 244, 632, 338, "#fff4e8")
    text(80, 275, "Nonzero multipliers", 17, rust, 700)
    for x, fill, edge in ((251, "#deebff", blue), (505, "#d6f5ee", teal)):
        out.append(f'<circle cx="{x}" cy="408" r="127" fill="{fill}" stroke="{edge}" stroke-width="2.5"/>')
    middle(251, 376, "U", 26, blue, 700)
    middle(251, 411, "|μ| = 1", 23, blue)
    middle(251, 455, "Elliptic", 23, blue, 700)
    middle(505, 376, "P", 26, teal, 700)
    middle(505, 411, "μ real, μ > 0", 19, teal)
    middle(505, 455, "Hyperbolic", 22, teal, 700)
    out.append(f'<path d="M378 300V408" stroke="{ink}" stroke-width="2"/>')
    out.append(f'<circle cx="378" cy="408" r="7" fill="{ink}"/>')
    box(304, 275, 148, 38, ink)
    middle(378, 301, "Identity  μ = 1", 17, "#ffffff", 700)
    middle(378, 565, "Outside U ∪ P   ·   Strictly loxodromic", 20, rust, 700)
    text(66, 618, "Only the identity belongs to both U and P.", 18, dim)
    text(66, 656, "Broad loxodromic includes hyperbolic.", 19, ink, 700)
    text(66, 700, "A parabolic map has a single fixed point and lies", 20, dim)
    text(66, 731, "outside this multiplier family.", 20, dim)

    text(790, 84, "B   /   LIE ALGEBRA", 17, teal, 700)
    text(790, 136, "Five adjoint weights", 34, ink, 700)
    text(790, 179, "H = diag(1, 0, −1) has three diagonal entries.", 21, dim)
    text(790, 211, "The grade of Eᵢⱼ is the row weight minus the column weight.", 18, dim)
    weights = (1, 0, -1)
    palette = {-2: "#174b94", -1: "#dbeaff", 0: "#edf1f5", 1: "#cef3ed", 2: "#066b60"}

    def label(k):
        return str(k).replace("-", "−")

    middle(1144, 254, "Column weight", 18, dim, 700)
    middle(861, 370, "Row", 18, dim, 700)
    middle(861, 396, "weight", 18, dim, 700)
    for j, w in enumerate(weights):
        middle(1000 + 144 * j, 291, label(w), 21, dim, 700)
    for i, a in enumerate(weights):
        y = 306 + 76 * i
        middle(915, y + 44, label(a), 21, dim, 700)
        for j, b in enumerate(weights):
            x, k = 1000 + 144 * j, a - b
            box(x - 69, y, 138, 70, palette[k], 8)
            middle(x, y + 46, label(k), 29, "#ffffff" if abs(k) == 2 else ink, 700)
    text(790, 587, "Grade", 18, dim, 700)
    text(790, 630, "dim gl₃", 18, ink, 700)
    text(790, 667, "dim sl₃", 18, ink, 700)
    for j, k in enumerate(range(-2, 3)):
        x = 941 + 101 * j
        count = sum(a - b == k for a in weights for b in weights)
        middle(x, 587, label(k), 20, dim, 700)
        middle(x, 630, count, 21, ink, 700)
        middle(x, 667, count - int(k == 0), 21, ink, 700)
    text(790, 721, "Trace zero removes one dimension from grade zero.", 19, dim)
    out.extend(["</g>", "</svg>"])
    return "\n".join(out) + "\n"


def main() -> None:
    default = Path(__file__).resolve().parents[1] / "docs/figures/projective-ratio-comparison.svg"
    output = Path(sys.argv[1]) if len(sys.argv) > 1 else default
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(render(), encoding="utf-8")
    print(output.resolve())


if __name__ == "__main__":
    main()
