"""Render delay matrices from the two count files and the analytic kernels."""
import csv
import math
import sys
from pathlib import Path
from xml.etree import ElementTree as ET

folder = Path(sys.argv[1] if len(sys.argv) > 1 else "out")
root = ET.Element("svg", xmlns="http://www.w3.org/2000/svg", width="1120",
                  height="709", viewBox="0 0 1120 709", role="img")
ET.SubElement(root, "title").text = "What comes back after a reversal?"
ET.SubElement(root, "desc").text = (
    "Twelve modes distinguish twelve delays. Three modes repeat. "
    "With growing frequency range the peak narrows, while a bounded "
    "range gives a common bound on the slope.")
ink, sub, teal, rust, grid = "#132e40", "#465e6e", "#00766b", "#ad411e", "#d7e3e9"


def el(tag, **kw):
    return ET.SubElement(root, tag, {k.replace("_", "-"): str(v) for k, v in kw.items()})


def txt(x, y, text, size=15, weight=400, fill=ink, anchor="start"):
    el("text", x=x, y=y, font_family="Arial, Helvetica, sans-serif", font_size=size,
       font_weight=weight, fill=fill, text_anchor=anchor).text = str(text)


def line(x, y, x2, y2, color=grid, width=1):
    el("line", x1=x, y1=y, x2=x2, y2=y2, stroke=color, stroke_width=width)


def shade(value):
    f = min(1., max(0., value/.4))
    return "#" + "".join(f"{round((1-f)*x+f*y):02x}"
                         for x, y in zip((233, 241, 242), (0, 118, 107)))


el("rect", width=1120, height=709, fill="white")
txt(32, 43, "What comes back after a reversal?", 30, 700)
txt(32, 74, "Each cell compares the chance of no report after a minus or plus pulse. Dark cells mark a strong return.", 16, 400, sub)
line(32, 93, 1088, 93)
for x, name, label in [(93, "timing_echo", "Twelve modes"), (427, "timing_repeat", "Three modes")]:
    txt(x+114, 126, label, 19, 700, ink, "middle")
    with (folder / (name+".csv")).open() as stream:
        rows = list(csv.DictReader(stream))
    assert len(rows) == 144
    for row in rows:
        i, j, a, b, n = map(int, row.values())
        el("rect", x=x+j*19, y=146+i*19, width=18, height=18, fill=shade((a-b)/n))
    for j in (0, 3, 6, 9, 11):
        txt(x+9+19*j, 395, j, 14, 400, sub, "middle")
        txt(x-10, 160+19*j, j, 14, 400, sub, "end")
    txt(x+114, 420, "Probe delay", 15, 600, sub, "middle")
txt(0, 0, "Preparation delay", 15, 600, sub, "middle")
root[-1].set("transform", "translate(41 259) rotate(-90)")
txt(710, 153, "Difference in quiet probability", 18, 700)
for j in range(40):
    el("rect", x=711+8*j, y=171, width=8.2, height=14, fill=shade(j/100))
txt(710, 207, "0", 14, 400, sub)
txt(1031, 207, "40 percentage points", 14, 400, sub, "end")
txt(710, 252, "The repeating pattern matters.", 17, 700)
txt(710, 278, "On the right, delays 0, 3, 6 and 9 give", 16, 400, sub)
txt(710, 301, "the same return in the population.", 16, 400, sub)
txt(710, 348, "Synthetic counts", 16, 700)
txt(710, 372, "200,000 fresh starts per sign and cell", 15, 400, sub)
txt(710, 395, "Deadline 0.25     ·     Baseline 0.76", 15, 400, sub)
line(32, 439, 1088, 439)
colors = [(4, "#7b8da0"), (16, rust), (64, teal)]
for j, (m, color) in enumerate(colors):
    line(709+j*120, 467, 730+j*120, 467, color, 3)
    txt(738+j*120, 472, f"{m} modes", 14, 600, color)
txt(32, 473, "Return amplitude near a match", 21, 700)
for x, period, title in [(85, True, "Fixed period, increasing bandwidth"),
                         (630, False, "Fixed bandwidth limit, increasing period")]:
    txt(x+212, 508, title, 17, 600, ink, "middle")
    for a in (0, .5, 1):
        y = 624-95*a
        line(x, y, x+423, y)
        txt(x-9, y+5, f"{a:g}", 14, 400, sub, "end")
    extent = .25 if period else 1
    for i in (-1, 0, 1):
        txt(x+211.5*(i+1), 668, f"{i*extent:g}", 14, 400, sub, "middle")
    for m, color in colors:
        pts = []
        for k in range(801):
            t = (k-400)*extent/400
            z = t if period else t/m
            value = sum(math.cos(math.tau*j*z) for j in range(m))/m
            pts.append(f"{x+423*k/800:.2f},{624-95*value:.2f}")
        el("polyline", points=" ".join(pts), fill="none", stroke=color, stroke_width=2.2)
    txt(x+211, 694, "Delay difference in periods" if period else "Delay difference in laboratory units",
        14, 600, sub, "middle")
ET.indent(root)
ET.ElementTree(root).write(folder / "timing_echo.svg", encoding="utf-8")
