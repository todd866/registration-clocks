"""Draw sampled beat-clock records and participation counts."""
import csv
import sys
from pathlib import Path

folder = Path(sys.argv[1] if len(sys.argv) > 1 else 'out')
with (folder/'beat_clock.csv').open() as f:
    rows = list(csv.DictReader(f))
ink, grey, rust, navy, green = '#142c43','#476275','#ac431d','#085e95','#00735a'
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1040" height="485" role="img">',
       '<title>Reversible motion and finite registration</title>',
       '<desc>One pair, four pairs and the tapered sensor keep accumulating time. The infinite clock levels near 0.411 as participation rises.</desc>',
       '<rect width="1040" height="485" fill="#f8fafb"/>',
       '<g font-family="Helvetica,Arial,sans-serif">']


def label(x,y,title,size=16,color=ink,anchor='start',weight=400):
    svg.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" font-weight="{weight}" fill="{color}">{title}</text>')


def panel(left,title,step,series):
    label(left,96,title,19,ink,'start',700)
    for j in range(5):
        y = 372-j*60
        label(left-10,y+5,j*step,15,grey,'end')
        svg.append(f'<path d="M{left} {y} h380" stroke="#cad6df"/>')
        label(left+j*95,396,j*6,15,grey,'middle')
    label(left+190,422,'Underlying motion',16,grey,'middle')
    for key,name,color,offset in series:
        coords=[(left+380*float(r['motion'])/24,372-60*float(r[key])/step) for r in rows]
        points=' '.join(f'{a:.2f},{b:.2f}' for a,b in coords)
        svg.append(f'<polyline points="{points}" fill="none" stroke="{color}" stroke-width="3"/>')
        label(left+387,coords[-1][1]+offset,name,15,color,'start',700)


label(35,40,'The same motion, different clocks',28,ink,'start',700)
label(35,66,'Each pair responds to its own phases. The joint clock multiplies all pair responses.',17,grey)
panel(54,'Registered time',4,[('clock_1','1 pair',rust,5),('clock_tapered','Tapered','#754796',5),('clock_4','4 pairs',navy,5),('clock_infinite','Infinite',green,5)])
panel(565,'Participating oscillators',200,[('active','Active',green,5),('full','Full',navy,5)])
label(35,462,'At motion 24 the infinite clock reads 0.4112. Of 746 active oscillators, 568 are in pairs using the full product.',16,ink)
svg.append('</g></svg>')
(folder/'beat_clock.svg').write_text('\n'.join(svg)+'\n')
