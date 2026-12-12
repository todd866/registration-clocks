"""Draw the two model panels from the deterministic Rust recursion."""
import csv
import math
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

folder = Path(sys.argv[1]) if len(sys.argv) == 2 else Path("out")
with (folder / "clocks.csv").open() as f:
    rows = [{k: float(x) for k, x in row.items()} for row in csv.DictReader(f)]
assert [p['lag'] for p in rows] == list(range(257))
svg = ET.Element('svg', xmlns="http://www.w3.org/2000/svg", viewBox="0 0 1040 494",
                 width="1040", height="494", role="img")
ET.SubElement(svg,'title').text = "Correlation of a binary state at two ages under the same renewal law"
ET.SubElement(svg, 'rect', width='1040',height='494', fill='#ffffff')
ink, faint, teal, rust = '#112c3d','#526676','#00776d','#ae4224'
def label(x,y,s,size=15,weight=400,color=ink,anchor='start'):
    ET.SubElement(svg,'text',x=str(x),y=str(y),fill=color,**{
        'font-family':'Arial, Helvetica, sans-serif','font-size':str(size),
        'font-weight':str(weight),'text-anchor':anchor}).text=s
def line(x,y,a,b,c,w=1,dash='none'):
    ET.SubElement(svg,'line',x1=str(x),y1=str(y),x2=str(a),y2=str(b),
                  stroke=c,**{'stroke-width':str(w),'stroke-dasharray':dash})

label(38,42,"One waiting law, two event rules",28,700)
label(38,71,"Expected sign correlation   ·   model clock with μ = 1.76",17,400,faint)
for x,c,name,dash in [(704,teal,"Fair redraw","none"),(877,rust,"Sign flip","7 4")]:
    line(x,57,x+32,57,c,3.5,dash)
    label(x+42,63,name,16,700,c)
for x0,age,title in [(77,'fresh','Fresh preparation'),(576,'age256','After 256 bins')]:
    def X(t): return x0+407*math.log1p(t)/math.log(257)
    def Y(p): return 381-242*p
    label(x0,116,title,19,700)
    for y in [0,0.25,0.5,0.75,1]:
        line(x0,Y(y),x0+407,Y(y),'#dce4e9')
        label(x0-12,Y(y)+5,f"{y:.2f}",13,400,faint,'end')
    for t in [0,1,3,7,15,31,64,128,256]:
        line(X(t),381,X(t),387,faint)
        label(X(t),404,str(t),13,400,faint,'middle')
    line(X(64),139,X(64),381,'#99a7ad',1.3,'3 5')
    for prefix,c,dash in [('redraw_',teal,'none'),('flip_',rust,'7 4')]:
        key=prefix+age
        points=' '.join(f"{X(p['lag']):.3f},{Y(p[key]):.3f}" for p in rows)
        ET.SubElement(svg,'polyline',fill="none",stroke=c,points=points,
            **{'stroke-width':'3.2','stroke-dasharray':dash,'stroke-linejoin':'round'})
        ET.SubElement(svg,'circle',cx=str(X(64)),cy=str(Y(rows[64][key])),r="4",fill=c)
    label(x0,436,"At lag 64",15,700)
    label(x0+89,436,"redraw %.4f"%rows[64]['redraw_'+age],15,700,teal)
    label(x0+239,436,"flip %.4f"%rows[64]['flip_'+age],15,700,rust)
label(520,476,"Laboratory lag in bins   ·   logarithmic spacing of 1 + lag   ·   exact discrete renewal recursion",15,400,faint,'middle')
ET.ElementTree(svg).write(folder / 'clocks.svg',encoding='utf-8',xml_declaration=True)
