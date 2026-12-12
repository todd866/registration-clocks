"""Reproduce the two tree geometries and the paired simulations."""
import math
import sys
from pathlib import Path
from xml.etree import ElementTree as ET

folder=Path(sys.argv[1] if len(sys.argv)>1 else "out")
rows=(folder/"relay.txt").read_text().splitlines()
data=[list(map(float,l.split())) for l in rows[3:8]]
switch=[l.split() for l in rows[-6:]]
assert [row[0] for row in data]==[63,255,1023,4095,16383]
assert [int(row[0]) for row in switch]==[255,255,1023,1023,4095,4095]
root=ET.Element("svg",xmlns="http://www.w3.org/2000/svg",width="1152",height="712",
                viewBox="0 0 1152 712",role="img")
ET.SubElement(root,"title").text="When wiring changes the next wait"
ET.SubElement(root,"desc").text=("The two trees have identical labelled degrees. "
    "At 16,383 units the fraction with exactly one report is larger on the comb. "
    "With an intermediate delay, the next-interval contrast changes sign.")
ink,sub,teal,rust,grey="#132e40","#465e6e","#00766b","#ad411e","#d7e3e9"
def el(tag,**kw):
    return ET.SubElement(root,tag,{k.replace("_","-"):str(v) for k,v in kw.items()})
def txt(x,y,s,z=15,b=400,c=ink,anchor="start"):
    el("text",x=x,y=y,font_family="Arial, Helvetica, sans-serif",font_size=z,
       font_weight=b,fill=c,text_anchor=anchor).text=s
def line(x,y,x2,y2,col=grey,w=1,dash="none"):
    el("line",x1=x,y1=y,x2=x2,y2=y2,stroke=col,stroke_width=w,stroke_dasharray=dash)
def dot(x,y,c,r=5):
    el("circle",cx=x,cy=y,r=r,fill=c)
el("rect",width=1152,height=712,fill="white")
txt(36,43,"Same first wait, different clocks",30,700)
txt(36,73,"Synthetic experiments   /   matched degree at every unit   /   independent exponential link clocks",17,400,sub)
line(36,95,1110,95)
for left,col,name in [(40,teal,"Balanced tree"),(609,rust,"Comb")]:
    txt(left,133,name,19,700,col)
    txt(left,159,"15 units",15,400,sub)
    txt(left,180,"14 links",15,400,sub)
    if col==teal:
        loc=[]
        for j in range(15):
            d=(j+1).bit_length()-1
            loc.append((left+134+(j+1-2**d+0.5)*354/2**d,116+d*32))
        parent=lambda v:(v-1)//2
    else:
        loc=[(left+132+50*i,168) for i in range(7)]
        loc+=[(left+132+50*i,120 if i%2==0 else 211) for i in range(7)]+[(left+432,211)]
        parent=lambda v:v-1 if v<7 else min(6,v-7)
    for j in range(1,15):
        line(*loc[parent(j)],*loc[j],col,2.5)
    for j in range(15):
        dot(*loc[j],col,7)
line(36,239,1110,239)
line(577,259,577,635)
txt(36,280,"Exactly one event by time 6",21,700)
txt(36,307,"Same first event in every paired run",15,400,sub)
txt(610,280,"A delayed signal reverses the contrast",21,700)
txt(610,307,"Change in chance the second wait exceeds 4 units",15,400,sub)
for x,c,name in [(48,teal,"Balanced"),(185,rust,"Comb")]:
    dot(x+5,334,c)
    txt(x+19,339,name,15,600,c)
line(302,334,337,334,sub,1.5,"5 4")
txt(347,339,"Limiting predictions",14,400,sub)
def X(k):
    return 99+104*k
def Y(p):
    return 576-(p-.18)*1130
for p in [.20,.25,.30,.35]:
    line(90,Y(p),533,Y(p))
    txt(80,Y(p)+5,f"{p:.0%}",14,400,sub,"end")
for (col,j,limit) in [(rust,4,.337025),(teal,3,.228396)]:
    line(89,Y(limit),533,Y(limit),col,1.7,"6 5")
    for i,row in enumerate(data):
        if i:
            line(X(i-1),Y(data[i-1][j]),X(i),Y(row[j]),col,2.5)
        dot(X(i),Y(row[j]),col,5)
for i,row in enumerate(data):
    txt(X(i),601,f"{int(row[0]):,}",14,400,sub,"middle")
txt(302,633,"Population size",15,500,sub,"middle")
txt(610,338,"Relative to instant reset, in percentage points",14,400,sub)
def B(p):
    return 921+1450*p
for p in [-.10,-.05,0,.05,.10]:
    line(B(p),361,B(p),577,sub if p==0 else grey)
    txt(B(p),601,f"{100*p:+.0f}" if p else "0",14,400,sub,"middle")
for i,row in enumerate(switch):
    y=380+(i//2)*78+(i%2)*33
    val=float(row[6])
    err=2*float(row[7])
    if i%2==0:
        txt(612,y+20,f"{int(row[0]):,}",16,700)
    txt(683,y+5,"Early" if not i%2 else "Late",15,500,sub)
    c=teal
    line(B(val-err),y,B(val+err),y,c,2.2)
    for xx in (B(val-err),B(val+err)):
        line(xx,y-5,xx,y+5,c,2)
    dot(B(val),y,c,5.5)
    txt(1114,y+5,f"{100*val:+.1f}",14,700,c,"end")
txt(860,633,"Early first wait ≤ 1     /     Late first wait > 4",15,500,sub,"middle")
line(36,654,1110,654)
txt(36,685,"Left uses rate 1/√N. Right uses inverse tree depth and bars of ±2 simulation standard errors. All times are in competition units.",15,400,sub)
ET.ElementTree(root).write(folder/"relay.svg",encoding="utf-8",xml_declaration=True)
