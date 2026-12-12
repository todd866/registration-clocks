"""Redraw the synthetic survival curves and held-out cohort decoding scores."""
import csv
import math
import re
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

folder = Path(sys.argv[1] if len(sys.argv) > 1 else "out")
with (folder / "competition.csv").open() as fp:
    rows = list(csv.DictReader(fp))
scores = re.findall(r"(\d+) starts per threshold and pattern.*?full (\d+)/80",
                    (folder / "competition.txt").read_text())
assert [int(s) for s, _ in scores] == [500, 4000, 24000]
root = ET.Element("svg", xmlns="http://www.w3.org/2000/svg",
                  width="1120", height="536", viewBox="0 0 1120 536", role="img")
ET.SubElement(root, "title").text = "A shared clock and memory revealed by selective measurement"
ET.SubElement(root, "desc").text = ("First-report survival under pair inhibition converges "
    "toward a power law with population size. Recovering a three-bit preparation "
    "from separate cohorts improves with the number of trials.")
ink, muted, blue, teal, rust, grid = "#122e3f","#456071","#3566a3","#00766b","#b04521","#dbe4e7"

def elem(tag, **attrs):
    return ET.SubElement(root,tag,{k.replace("_","-"):str(v) for k,v in attrs.items()})

def label(x,y,s,size=15,weight=400,color=ink,align="start"):
    elem("text",x=x,y=y,font_family="Arial, Helvetica, sans-serif",font_size=size,
         font_weight=weight,fill=color,text_anchor=align).text=s

def line(x,y,x1,y1,c=grid,w=1,dash="none"):
    elem("line",x1=x,y1=y,x2=x1,y2=y1,stroke=c,stroke_width=w,stroke_dasharray=dash)

elem("rect",width=1120,height=536,fill="#ffffff")
label(40,43,"One event record can hide several preparations",29,700)
label(40,73,"Synthetic pairwise competition    /    report strength 0.76    /    no sampled power-law waits",17,400,muted)
line(40,93,1080,93)
line(595,114,595,472)
label(40,133,"Time to the first report",21,700)
label(40,159,"Fraction still quiet, 40,000 starts per population",15,400,muted)
label(630,133,"Recovering the preparation",21,700)
label(630,159,"Three selective probes, 80 cohort patterns per setting",15,400,muted)

def x(t):
    return 91+448*math.log2(1+t)/8

def y(s):
    return 209-102*math.log10(max(s,0.01))

for s in [1,0.3,0.1,0.03,0.01]:
    line(x(0),y(s),x(255),y(s))
    label(78,y(s)+5,f"{s:g}",14,400,muted,"end")
for t in [0,1,3,7,15,31,63,127,255]:
    label(x(t),437,str(t),14,400,muted,"middle")
for n,c,xx in [(8,rust,57),(32,blue,160),(512,teal,272),(0,ink,393)]:
    dash="5 4" if not n else "none"
    line(xx,184,xx+22,184,c,2.7,dash)
    label(xx+29,189,"Limit" if not n else f"N = {n}",14,600,c)
    pts=[]
    for row in rows:
        if int(row["n"])!=(n or 512):
            continue
        s=float(row["observed" if n else "limit"])
        if s<0.01:
            break
        pts.append(f'{x(float(row["time"])):.2f},{y(s):.2f}')
    elem("polyline",points=" ".join(pts),stroke=c,stroke_width=2.8 if n else 1.8,
         fill="none",stroke_dasharray=dash,stroke_linejoin="round")
label(309,469,"Elapsed time  ·  log scale in 1 + time",15,500,muted,"middle")

def yy(p):
    return 413-204*p
for p in [0,0.25,0.5,0.75,1]:
    line(698,yy(p),1072,yy(p))
    label(685,yy(p)+5,f"{p:.0%}",14,400,muted,"end")
for j,(trials,k) in enumerate(scores):
    xx=760+124*j
    p=int(k)/80
    elem("rect",x=xx-38,y=yy(p),width=76,height=204*p,fill=teal,rx=2)
    label(xx,yy(p)-9,f"{k}/80",16,700,ink,"middle")
    label(xx,437,f"{int(trials):,}",14,400,muted,"middle")
line(699,yy(.125),1072,yy(.125),rust,2.5,"5 4")
label(888,469,"Starts per probe and preparation",15,500,muted,"middle")
line(40,489,1080,489)
label(40,516,"The dashed curve is the large-population limit.",14,400,muted)
label(630,516,"Dashed line at 1/8 for guessing a balanced pattern.",14,400,rust)
ET.ElementTree(root).write(folder/"competition.svg",encoding="utf-8",xml_declaration=True)
