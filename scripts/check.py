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
for name in ('figure9','observables','pulse','passage','clocks','deadline','competition','contrast','recovery'):
    text=(p / (name+'.txt')).read_text()
    check(len(text.splitlines())>=5,name+' truncated')
    check(not {'nan','inf','-inf'}.intersection(text.lower().split()),name+' nonfinite')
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
