"""Plot loss of clock progress per available oscillator in the sampled windows."""
import csv
from html import escape
import math
from pathlib import Path
import sys

folder = Path(sys.argv[1] if len(sys.argv) > 1 else "out")
with (folder / "prime_window.csv").open() as f:
    rows = list(csv.DictReader(f))
if [int(r["count"]) for r in rows] != [2**i for i in range(11)]:
    raise ValueError("Expected eleven nested pool sizes")

ink, grey, teal, orange = "#192d42", "#456078", "#066b68", "#b7491d"
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="536" viewBox="0 0 1000 536" role="img">',
       '<title>Loss of recorded progress per available oscillator</title>',
       '<desc>Both rules see the same phases. At 1024 oscillators, the joint product loses about 1.83 bits per available oscillator. Selecting the smallest gate loses about 0.017.</desc>',
       '<rect width="1000" height="536" fill="#fafbfc"/>',
       '<g font-family="Helvetica, Arial, sans-serif">']


def text(x, y, label, size=16, fill=ink, anchor="start", weight=400):
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{fill}" text-anchor="{anchor}" font-weight="{weight}">{escape(label)}</text>')


def axis(y, color, dash=""):
    svg.append(f'<path d="M78 {y} H918" stroke="{color}" stroke-width="1.3" {dash}/>')


def height(bits):
    return 419 - 108*bits


text(40, 44, "How much progress is lost per available oscillator?", 28, weight=700)
text(40, 76, "Loss of progress in bits per available oscillator. A higher value means less time registered.", 18, grey)
for x, label, color in [(50, "All gates multiplied", orange), (330, "Only the smallest gate active at each instant", teal)]:
    svg.append(f'<circle cx="{x}" cy="111" r="5" fill="{color}"/>')
    text(x+14, 117, label, 17, color, weight=600)
for k in (0, 1, 2):
    y = height(k)
    axis(y, "#98adbf", 'stroke-dasharray="5 5"' if k else "")
    text(56, y+6, str(k), 16, grey, "end")
text(80, 165, "2 bits per oscillator", 16, grey, weight=600)
text(80, 186, "Typical large-pool limit for fixed-length windows", 15, grey)
text(454, 302, "1 bit per oscillator for the infinite-time mean at fixed pool size", 15, grey)
for i, row in enumerate(rows):
    text(78+84*i, 449, row["count"], 15, grey, "middle")
for key, color in [("one_active_loss", teal), ("minus_log_mean", orange)]:
    values = [float(row[key]) / (int(row["count"])*math.log(2)) for row in rows]
    pts = [(78+84*i, height(v)) for i, v in enumerate(values)]
    coords = " ".join(f"{x},{y:.3f}" for x, y in pts)
    svg.append(f'<polyline points="{coords}" fill="none" stroke="{color}" stroke-width="3" stroke-linejoin="round"/>')
    for x, y in pts:
        svg.append(f'<circle cx="{x}" cy="{y:.3f}" r="5" fill="{color}" stroke="white" stroke-width="1.5"/>')
    text(933, pts[-1][1]+5, f"{values[-1]:.3f}", 15, color, weight=700)
text(498, 479, "Available oscillators in the pool", 17, ink, "middle", 600)
text(40, 513, "One synthetic phase sequence. Each window has length 0.36 and begins at the pool size times ln(4).", 15, grey)
svg.append("</g></svg>")
(folder / "prime_window.svg").write_text("\n".join(svg)+"\n")
