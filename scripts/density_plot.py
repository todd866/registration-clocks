"""Draw measured and limiting log slopes of the one-switch construction."""
import csv
import sys
from pathlib import Path

folder = Path(sys.argv[1] if len(sys.argv)>1 else 'out')
with (folder/'window_density.csv').open() as f:
    rows = list(csv.DictReader(f))
ink, secondary = '#182e44', '#476275'
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1000" height="535" viewBox="0 0 1000 535" role="img">',
       '<title>Short intervals with few active oscillators</title>',
       '<desc>For one, two and four oscillators the observed ratios of negative log duration fraction to budget approach one third, one fifth, and one ninth.</desc>',
       '<rect width="1000" height="535" fill="#f8fafb"/>',
       '<g font-family="Helvetica,Arial,sans-serif">']


def label(x,y,title,size=16,color=ink,anchor='start',weight=400):
    svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" font-weight="{weight}" fill="{color}">{title}</text>')


def y(v):
    return 425 - 850*v


label(40,42,'How quickly does the low-dimensional interval shrink?',28,ink,'start',700)
label(40,74,'Dots show the simulated decay exponent  −ln(time fraction) / B.  Dashed lines show the predicted limits.',17,secondary)
for value in (0,0.1,0.2,0.3):
    yy=y(value)
    label(70,yy+5,str(value),15,secondary,'end')
    svg.append(f'<path d="M83 {yy} H752" stroke="#dae1e8"/>')
for i, budget in enumerate((32,64,128,256,512)):
    label(92+i*162,450,str(budget),16,secondary,'middle')
for d,color,frac in [(1,'#aa3c15','1/3'), (2,'#075d88','1/5'), (4,'#147259','1/9')]:
    group=[r for r in rows if int(r['low_count'])==d]
    yy=y(1/(2*d+1))
    svg.append(f'<path d="M83 {yy} H752" stroke="{color}" stroke-dasharray="5 5" opacity="0.8"/>')
    label(776,yy+2,f'{d} active',18,color,'start',700)
    label(776,yy+24,'Limit  '+frac,16,secondary)
    coords=[(92+162*i,y(float(r['observed_exponent']))) for i,r in enumerate(group)]
    points=' '.join(f'{a},{b:.2f}' for a,b in coords)
    svg.append(f'<polyline points="{points}" fill="none" stroke="{color}" stroke-width="3"/>')
    for a,b in coords:
        svg.append(f'<circle cx="{a}" cy="{b:.2f}" r="5" fill="{color}" stroke="white" stroke-width="1"/>')
label(412,480,'Suppression B  =  −ln(mean clock rate)',18,ink,'middle',600)
label(40,515,'Each run starts with the indicated count and switches once to a larger pool. All phase offsets are fixed in advance.',16,secondary)
svg.append('</g></svg>')
(folder/'window_density.svg').write_text('\n'.join(svg)+'\n')
