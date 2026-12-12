"""Draw the smooth trajectory and the sharp upper envelope from the Rust output."""
import math
import sys
from pathlib import Path
from xml.etree import ElementTree as ET

folder = Path(sys.argv[1] if len(sys.argv) > 1 else "out")
rows = (folder / "clock_shadow.txt").read_text().splitlines()
pairs = [line.split() for line in rows[2:18:2]]
paths = [list(map(float, line.split())) for line in rows[21:102]]
assert len(paths) == 81 and paths[40][0] == 0
root = ET.Element("svg", xmlns="http://www.w3.org/2000/svg", width="1120",
                  height="550", viewBox="0 0 1120 550", role="img")
ET.SubElement(root, "title").text = "A corner in the estimate, a smooth history underneath"
ET.SubElement(root, "desc").text = (
    "The upper envelope has a cusp at time zero. A delayed reading recovers "
    "the smooth score. As the number of equal modes grows, readings concentrate "
    "near the cusp and the mean gap to the true score approaches one.")
ink, sub, teal, rust, grey = "#132e40", "#465e6e", "#00766b", "#ad411e", "#d7e3e9"


def el(tag, **kw):
    return ET.SubElement(root, tag, {k.replace("_", "-"): str(v) for k, v in kw.items()})


def txt(x, y, s, z=15, b=400, c=ink, anchor="start"):
    el("text", x=x, y=y, font_family="Arial, Helvetica, sans-serif", font_size=z,
       font_weight=b, fill=c, text_anchor=anchor).text = str(s)


def line(x, y, x2, y2, col=grey, w=1, dash="none"):
    el("line", x1=x, y1=y, x2=x2, y2=y2, stroke=col, stroke_width=w, stroke_dasharray=dash)


def curve(points, color, dash="none"):
    el("polyline", points=" ".join(f"{x:.2f},{y:.2f}" for x, y in points),
       fill="none", stroke=color, stroke_width=2.5, stroke_dasharray=dash)


el("rect", width=1120, height=550, fill="white")
txt(32, 44, "A corner in the estimate, a smooth history underneath", 29, 700)
txt(32, 76, "Two experiments with the same measurement rule", 16, 400, sub)
line(32, 97, 1088, 97)
line(546, 119, 546, 515)
txt(32, 140, "A    One trajectory through the corner", 20, 700)
txt(32, 167, "Score relative to the global maximum", 16, 400, sub)
txt(571, 140, "B    Independent modes with equal weights", 20, 700)
txt(571, 167, "Unit total activity at every population size", 16, 400, sub)
for x, s, col in [(36, "Upper envelope", rust), (238, "Actual score", teal),
                  (573, "Mean gap to actual score", rust), (834, "RMS distance to corner", teal)]:
    line(x, 202, x+20, 202, col, 3)
    txt(x+28, 207, s, 15, 600, col)
el("circle", cx=406, cy=202, r=5, fill="white", stroke=teal, stroke_width=2)
txt(419, 207, "From delay", 15, 600, teal)
for i in range(4):
    y = 243+66*i
    line(72, y, 503, y)
    txt(60, y+5, str(-i), 14, 400, sub, "end")
for i in range(5):
    txt(72+431*i/4, 470, f"{i/2-1:g}", 14, 400, sub, "middle")
def coords(row, idx):
    return 72+(row[0]+1)*431/2, 243+66*row[idx]


for col, idx in [(rust, 4), (teal, 3)]:
    curve([coords(row, idx) for row in paths], col)
for row in paths[::8]:
    x, y = coords(row, 5)
    el("circle", cx=x, cy=y, fill="white", stroke=teal, stroke_width=2, r=4.5)
txt(287, 502, "Time along the trajectory", 15, 600, sub, "middle")
txt(287, 527, "Open circles use a second reading 0.25 time units later.", 14, 400, sub, "middle")
for i in range(5):
    y = 441-198*i/4
    line(619, y, 1055, y)
    txt(608, y+5, f"{i/4:g}", 14, 400, sub, "end")
for col, idx in [(rust, 3), (teal, 2)]:
    points = []
    for r in pairs:
        n = int(r[0])
        x = 619+436*(math.log2(n)-1)/13
        y = 441-198*(math.sqrt(float(r[idx])) if idx == 2 else float(r[idx]))
        points.append((x, y))
        el("circle", cx=x, cy=y, r=4.5, fill=col)
        if idx == 3:
            txt(x, 470, f"{n:,}", 13, 400, sub, "middle")
    curve(points, col)
txt(837, 502, "Number of modes (log scale)", 15, 600, sub, "middle")
txt(837, 527, "Each point sums the binomial probabilities of all sign counts.", 14, 400, sub, "middle")
ET.indent(root)
ET.ElementTree(root).write(folder / "clock_shadow.svg", encoding="utf-8")
