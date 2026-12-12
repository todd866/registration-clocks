"""Plot finite-difference convergence and the analytic radius test."""
from pathlib import Path
import csv
import math
import sys

folder = Path(sys.argv[1] if len(sys.argv) > 1 else 'out')
with (folder / 'clock_balance.csv').open() as inp:
    data = list(csv.DictReader(inp))
ink, grey = '#142c43', '#466172'
blue, orange, green = '#085e95', '#ac431d', '#00735a'
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1060" height="515" role="img">',
       '<title>Balance residuals and the cost of recording collapse</title>',
       '<desc>The transformed equations converge at second order. Keeping speed bounded permits an increasing velocity gradient.</desc>',
       '<rect width="1060" height="515" fill="#f8fafb"/>',
       '<g font-family="Helvetica,Arial,sans-serif">']


def label(x,y,title,size=16,color=ink,anchor='start',weight=400):
    svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" font-weight="{weight}" fill="{color}">{title}</text>')


def curve(x,values,color,dash=False):
    points=' '.join(f'{x+i*345/(len(values)-1):.2f},{v:.2f}' for i,v in enumerate(values))
    attr='stroke-dasharray="6 5"' if dash else ''
    svg.append(f'<polyline points="{points}" fill="none" stroke="{color}" stroke-width="3" {attr}/>')


label(36,40,'What changes when a fluid has local clocks?',28,ink,'start',700)
label(36,71,'Left   Numerical check on a smooth shear.                         Right   Analytic scaling model near collapse.',16,grey)
for x,title,labels,xt,axis in [
    (75,'Maximum balance error',['1','10⁻²','10⁻⁴','10⁻⁶','10⁻⁸'],[0,1,2,3,4],'Step halvings from 0.02'),
    (587,'Speed / radius, relative to start',['256','64','16','4','1'],[0,2,4,6,8],'Radius halvings from 1')]:
    label(x,113,title,19,ink,'start',700)
    for i,name in enumerate(labels):
        yy=145+57*i
        svg.append(f'<path d="M{x} {yy} h345" stroke="#cdd9e3"/>')
        label(x-10,yy+5,name,15,grey,'end')
        label(x+345*i/4,398,xt[i],15,grey,'middle')
    label(x+172,425,axis,16,grey,'middle')
for key,name,color,dy in [('mass','Mass',green,5),('momentum_x','Momentum',blue,10),('energy','Energy',orange,-3)]:
    rows=[r for r in data if r['law']==key]
    for field in ['naive','corrected']:
        vals=[145-28.5*math.log10(float(r[field])) for r in rows]
        curve(75,vals,color,field=='naive')
        if field=='corrected':
            label(429,vals[-1]+dy,name,15,color,'start',700)
label(429,187,'Uncorrected',14,grey)
curve(587,[373,145],orange)
curve(587,[373,373],green)
label(942,151,'Rate ∝ r',16,orange,'start',700)
label(942,378,'Rate ∝ r²',16,green,'start',700)
label(36,466,'Halving the step cuts each corrected error by about four. The dashed mass and momentum traces overlap.',16,ink)
label(36,491,'For source speed 1/r and constant slice density, a rate proportional to r keeps speed bounded as r shrinks.',16,ink)
svg.append('</g></svg>')
(folder/'clock_balance.svg').write_text('\n'.join(svg)+'\n')
