"""Draw the local network comparison from the Rust output."""
import math
import sys
from pathlib import Path
from xml.etree import ElementTree as ET

folder = Path(sys.argv[1] if len(sys.argv) > 1 else "out")
rows = (folder / "local_clock.txt").read_text().splitlines()
table = [row.split() for row in rows[2:14]]
cycle = list(map(float, rows[-2].split()[-3:]))
root = ET.Element("svg", xmlns="http://www.w3.org/2000/svg", width="1120",
                  height="534", viewBox="0 0 1120 534", role="img")
ET.SubElement(root, "title").text = "Competition and recovery on the same links"
ET.SubElement(root, "desc").text = (
    "On a cycle with two neighbours, first survival drops below the power law. "
    "With growing degree, exactly one report is more likely on the ring than "
    "the hypercube. The two probabilities are close when recovery is off.")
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


el("rect", width=1120, height=534, fill="white")
txt(32, 43, "Competition and recovery on the same links", 29, 700)
txt(32, 76, "Synthetic networks    /    Fresh starts    /    Report strength 0.76", 16, 400, sub)
line(32, 97, 1088, 97)
line(534, 119, 534, 502)
txt(32, 139, "A    Probability of no report", 20, 700)
txt(32, 167, "2,048 units with two neighbours each", 16, 400, sub)
txt(563, 139, "B    Probability of exactly one report by time 6", 20, 700)
txt(563, 167, "Both networks have k neighbours per unit and 2ᵏ units", 16, 400, sub)
for x, label, col in [(38, "Power law", sub), (188, "Cycle", rust),
                      (568, "Hypercube", teal), (730, "Ring", rust)]:
    if label == "Cycle":
        el("circle", cx=x+12, cy=202, fill=col, r=5)
    else:
        line(x, 202, x+24, 202, col, 3)
    txt(x+32, 207, label, 15, 600, col)
line(844, 202, 868, 202, sub, 2, "5 4")
txt(876, 207, "Recovery off", 15, 600, sub)

# Log scale. Only the three filled circles are finite-cycle estimates.
def sy(p):
    return 236 - 88*math.log10(p)


for prob in [1, .3, .1, .03, .01]:
    y = sy(prob)
    line(80, y, 480, y)
    txt(69, y+5, f"{prob:.0%}", 14, 400, sub, "end")
for t in [0, 4, 8, 12, 16]:
    txt(80+25*t, 456, t, 14, 400, sub, "middle")
curve([(80+25*i/10, sy((1+i/10)**(-.76))) for i in range(161)], sub)
for t, p in zip([1, 6, 16], cycle):
    el("circle", cx=80+25*t, cy=sy(p), fill=rust, r=5)
    txt(70+25*t if t == 16 else 91+25*t, sy(p)+5, f"{100*p:.2f}%", 15,
        600, rust, "end" if t == 16 else "start")
txt(280, 488, "Time since preparation", 15, 600, sub, "middle")
txt(280, 512, "Logarithmic probability scale", 14, 400, sub, "middle")

def py(p):
    return 429-1400*(p-.2)


for p in [.20, .24, .28, .32]:
    y = py(p)
    line(614, y, 1044, y)
    txt(604, y+5, f"{p:.0%}", 14, 400, sub, "end")
for i in range(6):
    txt(614+86*i, 456, 4+2*i, 14, 400, sub, "middle")
for j, col in [(0, teal), (1, rust)]:
    group = table[j::2]
    for idx, dash in [(8, "5 4"), (5, "none")]:
        pts = [(614+86*i, py(float(r[idx]))) for i, r in enumerate(group)]
        curve(pts, col, dash)
        if idx == 5:
            for (x, y), r in zip(pts, group):
                d = 1400*1.96*float(r[6])
                line(x, y-d, x, y+d, col, 2)
                el("circle", cx=x, cy=y, fill=col, r=4)
txt(829, 488, "Neighbours per unit (k)", 15, 600, sub, "middle")
txt(829, 512, "Solid lines show recovery with ±1.96 simulation SE", 14, 400, sub, "middle")
ET.indent(root)
ET.ElementTree(root).write(folder / "local_clock.svg", encoding="utf-8")
