"""Draw the two recoverability orders from enumerated three-label configurations."""
from itertools import product
from pathlib import Path
import sys

folder = Path(sys.argv[1] if len(sys.argv) > 1 else "out")
ink, grey, blue, green = "#102d43","#476275","#14588a","#00695b"
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1060" height="570" viewBox="0 0 1060 570" role="img">',
       '<title>Which comparisons can be recovered?</title>',
       '<desc>Three phase labels yield five equivalent measurement classes for signed differences and eight for overlap alone. Lines run from each smaller class to the next larger one.</desc>',
       '<rect width="1060" height="570" fill="#f8fafb"/>',
       '<g font-family="Helvetica,Arial,sans-serif">']


def label(x,y,text,size=16,color=ink,align="middle",weight=400):
    svg.append(f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" text-anchor="{align}" font-weight="{weight}">{text}</text>')


def panel(center,color,signed):
    edges=["AB","BC","AC"]
    values=[]
    for a,b,c in product(range(4),repeat=3):
        row=[(a-b)%4,(b-c)%4,(a-c)%4]
        values.append(row if signed else [x==2 for x in row])
    def recover(mask):
        undecided=0
        for x,y in product(values,repeat=2):
            diff=sum(1<<k for k in range(3) if x[k]!=y[k])
            if not diff & mask:
                undecided |= diff
        return 7 ^ undecided
    classes=sorted(set(map(recover,range(8))))
    assert len(classes)==(5 if signed else 8)
    coords={0:(center,437),7:(center,173)}
    for i in range(3):
        coords[1<<i]=(center+(i-1)*158,305 if signed else 349)
        coords[7^(1<<i)]=(center+(1-i)*158,261)
    for a,b in product(classes,repeat=2):
        if a==b or a&b!=a or any(a!=k!=b and a&k==a and k&b==k for k in classes):
            continue
        x,y=coords[a]
        u,v=coords[b]
        svg.append(f'<path d="M{x} {y} L{u} {v}" stroke="{color}" stroke-opacity=".55" stroke-width="2.4"/>')
    for k in classes:
        x,y=coords[k]
        txt={0:"None",7:"All three"}.get(k," + ".join(e for i,e in enumerate(edges) if k&(1<<i)))
        svg.append(f'<rect x="{x-58}" y="{y-19}" width="116" height="38" rx="10" fill="{color}"/>')
        label(x,y+6,txt,16,"white","middle",600)


label(38,45,"Same three phases, different records",30,ink,"start",700)
label(38,78,"Read upward. Each box lists the comparisons that can be recovered exactly from the retained readings.",18,grey,"start")
label(269,123,"Signed differences  ·  5 classes",21,blue,"middle",700)
label(791,123,"Overlap alone  ·  8 classes",21,green,"middle",700)
panel(269,blue,True)
panel(791,green,False)
label(269,496,"Any two determine the third.",18,blue,"middle",600)
label(791,496,"Each pair can supply new information.",18,green,"middle",600)
label(38,541,"Lines indicate information inclusion. The diagram assigns no time, distance or direction of physical motion.",17,grey,"start")
svg.append('</g></svg>')
(folder/"record_order.svg").write_text("\n".join(svg)+"\n")
