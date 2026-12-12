"""Marginal and order-sensitive statistics from the same simulated intervals."""
from pathlib import Path
import sys
import xml.etree.ElementTree as ET

folder = Path(sys.argv[1] if len(sys.argv) > 1 else 'out')
entries = [line.split() for line in (folder/'recovery.txt').read_text().splitlines()[3:10]]
assert [r[0] for r in entries] == ['reset','background','local-1','local-4',
                                      'local-16','local-64','local-256']
root = ET.Element('svg', xmlns='http://www.w3.org/2000/svg', width='1120', height='536',
                  viewBox='0 0 1120 536', role='img')
ET.SubElement(root,'title').text = 'Local recovery changes the ordering of waits'
ET.SubElement(root,'desc').text = ('A similar proportion of long gaps can accompany very '
   'different probabilities of consecutive long gaps. Error bars are two batch standard errors.')
ink, dim, teal, rust, grey = '#122e3f','#456071','#00766b','#ae4224','#dbe5eb'

def add(tag, **attrs):
    ET.SubElement(root,tag,{k.replace('_','-'):str(v) for k,v in attrs.items()})

def label(x,y,s,size=15,bold=400,c=ink,align='start'):
    ET.SubElement(root,'text',{'font-family':'Arial, Helvetica, sans-serif',
        'font-size':str(size),'font-weight':str(bold),'text-anchor':align,
        'fill':c,'x':str(x),'y':str(y)}).text=s

def line(ax,ay,bx,by,c=grey,w=1):
    add('line',x1=ax,y1=ay,x2=bx,y2=by,stroke=c,stroke_width=w)

add('rect',width=1120,height=536,fill='#ffffff')
label(38,43,'How much of the last interval survives?',29,700)
label(38,73,'Synthetic sequences   /   128 units   /   60,000 consecutive intervals per condition',17,400,dim)
line(38,93,1082,93)
label(38,128,'Recovery rule',17,700)
label(228,128,'How often is a wait long?',19,700)
label(633,128,'How much does the previous wait matter?',19,700)
label(228,155,'Fraction longer than 4 units',15,400,dim)
label(633,155,'Change after a long versus a short wait, in points',15,400,dim)
add('rect',x=29,y=297,width=1062,height=38,rx=5,fill='#e9f5f3')
def x(p):
    return 242+286*(p-.28)/.08
def u(p):
    return 663+328*p/.2
for p in [.28,.30,.32,.34,.36]:
    line(x(p),177,x(p),452)
    label(x(p),475,f'{p:.0%}',14,400,dim,'middle')
for p in [0,.05,.10,.15,.20]:
    line(u(p),177,u(p),452,dim if p==0 else grey)
    label(u(p),475,f'{100*p:.0f}',14,400,dim,'middle')
names=['Instant reset','Background','Local  L = 1','Local  L = 4','Local  L = 16','Local  L = 64','Local  L = 256']
for i,row in enumerate(entries):
    y=193+41*i
    share,delta,se=[float(row[j]) for j in (2,4,6)]
    label(38,y+5,names[i],16,700 if i==3 else 400)
    add('circle',cx=x(share),cy=y,r=6,fill=teal)
    label(600,y+5,f'{share:.2%}',15,600,teal,'end')
    a,b=u(delta-2*se),u(delta+2*se)
    line(a,y,b,y,rust,2)
    for xx in [a,b]:
        line(xx,y-5,xx,y+5,rust,2)
    add('circle',cx=u(delta),cy=y,r=5,fill=rust)
    label(1075,y+5,f'{delta*100:+.2f}',15,600,rust,'end')
line(38,490,1082,490)
label(38,518,'Short waits are at most 1 unit. Higher L speeds recovery. Bars show two batch standard errors on either side.',15,400,dim)
ET.ElementTree(root).write(folder/'recovery.svg',encoding='utf-8',xml_declaration=True)
