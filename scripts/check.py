"""Cross-check generated artifacts against equations and numerical tolerances."""
import csv, json, math, os, xml.etree.ElementTree as ET
from pathlib import Path

def check(p, message):
    if not p:
        raise SystemExit(message)

def close(x,y,eps=2e-10):
    check(math.isclose(x,y,abs_tol=eps,rel_tol=eps),f"mismatch {x} vs {y}")

p=Path("out")
ET.parse(p / "clocks.svg")
with (p / "clocks.csv").open() as fp, open("results/clocks.csv") as ref:
    curves=list(csv.DictReader(fp))
    reference=list(csv.DictReader(ref))
check(len(curves)==len(reference)==257,"wrong number of lags")
for i,(r,s) in enumerate(zip(curves,reference)):
    for key,x in r.items():
        close(float(x),float(s[key]))
    close(float(r['lag']),i)
    close(float(r['literal_mass']),(i+1)**(-0.76))
    close(float(r['normalized_mass']),1.)
for name in ('figure9','observables','pulse','passage','clocks','deadline','competition','contrast','recovery','relay','local_clock','clock_shadow'):
    text=(p / (name+'.txt')).read_text()
    check(len(text.splitlines())>=5,name+' truncated')
    check(not {'nan','inf','-inf'}.intersection(text.lower().split()),name+' nonfinite')
shadow=(p/"clock_shadow.txt").read_text().splitlines()
check(len(shadow)==109,"incomplete shadow experiment")
for j,line in enumerate(shadow[2:18]):
    size,kind,*vals=line.split()
    n=int(size)
    check(n==[2,4,16,64,256,1024,4096,16384][j//2] and kind==("equal","half")[j%2],
          "incorrect sign ensemble")
    moment,gap,proxy,delay_error=map(float,vals)
    close(moment,1/n if kind=="equal" else .25+.25/(n-1),1e-8)
    if kind=="equal":
        # E|sum of n fair signs|/n for even n, evaluated in log space.
        q=math.exp(math.lgamma(n+1)-2*math.lgamma(n//2+1)-n*math.log(2))
        close(gap,1-q,1e-8)
    else:
        close(gap,.5)
    check(7**(-1.76)<=proxy<=7**(-.76) and 0<=delay_error<1e-10,"sign reconstruction")
for i,line in enumerate(shadow[21:102]):
    t,x,y,total,r,delayed,truth,proxy=map(float,line.split())
    close(t,(i-40)/40)
    close(x,t*t)
    close(y,2*t)
    close(total,2+t*t)
    close(r,abs(t)*math.sqrt(4+t*t),1e-6)
    close(delayed,total)
    close(truth,7**(-.76-total),1e-8)
    close(proxy,7**(-.76-math.hypot(x,y)),1e-8)
for row in shadow[-4:]:
    t,dual,dual_cap,single,single_cap=map(float,row.split())
    close(dual,dual_cap)
    close(single,single_cap)
    close(dual,.001*(1+2/t))
    close(single,.001*(1+4/t**2))
shadow_plot=ET.parse(p/"clock_shadow.svg")
lines=shadow_plot.findall(".//{http://www.w3.org/2000/svg}polyline")
check([len(v.get("points").split()) for v in lines]==[81,81,8,8],"shadow plot size")
check(lines[0].get("points").split()[40]=="287.50,243.00" and
      lines[1].get("points").split()[40]=="287.50,375.00","crossing hidden or inverted")
local=(p/"local_clock.txt").read_text().splitlines()
check(len(local)==22,"incomplete local clock results")
marks=ET.parse(p/"local_clock.svg").findall(".//{http://www.w3.org/2000/svg}circle")
for i,row in enumerate(local[2:14]):
    n,k,g,m,*rest=row.split()
    z,one,se,reset,off,delta,sd=map(float,rest)
    check(int(n)==2**int(k) and int(k)==4+2*(i//2) and g==("cube","ring")[i%2]
          and int(m)>0 and se>0 and sd>0 and 0<z<1,"network or sample mismatch")
    check(all(0<x<1-z for x in (one,reset,off)), "invalid report probabilities")
    close(one-off,delta,2e-6)
    check(any(v.get("fill")==("#00766b","#ad411e")[i%2]
              and abs(float(v.get("cx"))-(614+86*(i//2)))<.01
              and abs(float(v.get("cy"))-(429-1400*(one-.2)))<.01 for v in marks),
          "incorrect one-event plot")
for i,row in enumerate(local[17:21]):
    n,m,alive,safe,s1,s6,s16=map(float,row.split())
    check(n==32*4**i and m>0 and 1>s1>s6>s16>0 and alive>=safe
          and abs(safe-.25)<.01 and abs(alive-math.exp(-1))<.01,"cycle controls")
for s,t in zip(local[-1].split()[-3:],(1,6,16)):
    close(float(s),(1+t)**(-.76),1e-6)
tree_plot=ET.parse(p/"relay.svg")
relay=(p/"relay.txt").read_text().splitlines()
dots=tree_plot.findall(".//{http://www.w3.org/2000/svg}circle")
for i,row in enumerate(relay[3:8]):
    n,m,p0,pb,pc,d,se=map(float,row.split())
    check(n==2**(6+2*i)-1 and m>0 and 0<=pb<=1-p0 and 0<=pc<=1-p0,"relay probabilities")
    close(pc-pb,d,2e-6)
    check(se>=0 and abs(p0-7**(-.76))<.04,"relay paired sample")
    for color,share in [("#ad411e",pc),("#00766b",pb)]:
        check(any(v.get("fill")==color and abs(float(v.get("cx"))-(99+104*i))<.01
                  and abs(float(v.get("cy"))-(576-1130*(share-.18)))<.01 for v in dots),
              "wrong topology or series in relay plot")
for line in relay[-6:]:
    n,group,m,tree,reset,limit,diff,se=line.split()
    close(float(tree)-float(reset),float(diff),2e-6)
    check(float(se)>0 and int(m)>0 and int(n)>0 and group in ("early","late"),"delay experiment")
ET.parse(p/"recovery.svg")
recovery=(p/"recovery.txt").read_text().splitlines()
for row in recovery[3:10]:
    s1,s4,s16,serial,shuffled,se=map(float,row.split()[1:])
    check(1>=s1>=s4>=s16>=0 and abs(serial)<=1 and abs(shuffled)<=1 and se>=0,
          "invalid recovery summary")
budgets=[r for r in recovery if r.split() and r.split()[0].isdigit()]
check(len(budgets)==8,"missing recovery controls")
for row in budgets:
    n,r,life,sample,exact,lower,upper=map(float,row.split())
    close(upper,(r+16/n)/(16+r),1e-5)
    check(lower<=exact<=upper and abs(sample-exact)<.02 and abs(life-1/16)<.005,
          "single-emitter recovery mismatch")
ET.parse(p/"competition.svg")
with (p/"competition.csv").open() as fp:
    competition=list(csv.DictReader(fp))
check(len(competition)==324, "competition curve size")
for j,n in enumerate([8,32,128,512]):
    curve=competition[j*81:(j+1)*81]
    last=1.
    for i,row in enumerate(curve):
        check(int(row["n"])==n, "competition population")
        t=2**(i/10)-1
        close(float(row["time"]),t)
        close(float(row["limit"]),(1+t)**(-.76))
        s=float(row["observed"])
        check(0<=s<=last,"competition survival not monotone")
        if i==0:
            close(s,1.)
        last=s
result=json.loads((p/'baselines.json').read_text())
if os.environ.get("CHI_DATA"):
    check(result["physionet"]["status"]=="ran","missing PhysioNet output")
    orig=json.loads(Path("results/baselines-chi.json").read_text())
    for key in ('hill_pre','hill_med','survival_pre','survival_med'):
        close(result['physionet']['c2'][key],orig['physionet']['c2'][key],1e-5)
print("Checked 257 lags, probability normalization, reference curves, figure and output files.")
