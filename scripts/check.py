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
for name in ('figure9','observables','pulse','passage','clocks','deadline','competition','contrast','recovery','relay','local_clock','clock_shadow','timing_echo','prime_time'):
    text=(p / (name+'.txt')).read_text()
    check(len(text.splitlines())>=5,name+' truncated')
    check(not {'nan','inf','-inf'}.intersection(text.lower().split()),name+' nonfinite')
ET.parse(p / "prime_window.svg")
ET.parse(p / "window_density.svg")
ET.parse(p / "record_order.svg")
with (p / "record_order.csv").open() as inp:
    records = list(csv.DictReader(inp))
check(len(records)==4, "record order trial count")
for n, row in enumerate(records, 2):
    edges = math.comb(n,2)
    total = 2**edges
    check(int(row["labels"])==n and int(row["masks"])==total, "record count")
    check(int(row["ordered_checks"])==total**2, "ordered comparisons")
    check(int(row["classes"])==[2,5,15,52][n-2], "partition count")
    check(int(row["incomparable_pairs"])==[0,3,60,1020][n-2], "incomparable classes")
    check(int(row["all_additions"])==edges*total//2, "one-edge extensions")
    check(int(row["redundant_additions"])==[0,3,96,3620][n-2], "redundant comparisons")
    check(int(row["unsigned_classes"])==total and int(row["unsigned_redundant"])==0,
          "unsigned pair ambiguity")
ET.parse(p / "clock_balance.svg")
with (p / "clock_balance.csv").open() as inp:
    balances = list(csv.DictReader(inp))
check(len(balances)==15, "missing conservation trials")
for i, row in enumerate(balances):
    check(row["law"]==("mass","momentum_x","energy")[i//5], "wrong balance law")
    close(float(row["step"]),0.02/(2**(i%5)))
    err = float(row["corrected"])
    check(0 < err < 0.0005 and float(row["naive"]) > 0.02, "balance residual")
    if i%5:
        check(3.9 < float(balances[i-1]["corrected"])/err < 4.1, "convergence order")
with (p / "clock_slice.csv").open() as inp:
    probes = list(csv.DictReader(inp))
check(len(probes) == 129, "missing shear probes")
for i, row in enumerate(probes):
    x, q, d1, d4, est, slope = map(float, row.values())
    close(x, i/128)
    denom = math.exp(-1) + 0.05*math.sin(math.tau*x)
    close(q, math.exp(-1)/denom, 1e-8)
    close(slope, -0.05*math.tau*math.cos(math.tau*x)/denom)
    close(d1, 0., 1e-7)
    close(d4, -3*q*slope, 1e-6)
    close(est, slope, 1e-6)
ET.parse(p / "beat_clock.svg")
with (p / "beat_clock.csv").open() as inp:
    beats = list(csv.DictReader(inp))
check(len(beats) == 385, "missing beat samples")
last = [0.0]*4
for i, row in enumerate(beats):
    t = float(row["motion"])
    close(t, i/16)
    active, full = int(row["active"]), int(row["full"])
    check(2*max(0, math.floor(12*t)-max(8,math.ceil(8*t))+1) <= full <= active <= 1536,
          "beat count outside band")
    check(math.isfinite(float(row["log_rate"])) and float(row["log_rate"]) <= min(0,3-t),
          "invalid rate")
    clocks = [float(row["clock_"+k]) for k in ("1","4","32","infinite")]
    check(t >= clocks[0] >= clocks[1] >= clocks[2] >= clocks[3] >= 0, "cutoff order")
    check(all(a <= b for a,b in zip(last, clocks)) and clocks[3] <= 53/54, "clock budget")
    for n,c in zip((1,4,32),clocks):
        if n >= 32*t:
            close(c, clocks[3])
    control = float(row["clock_tapered"])
    check(max(clocks[0]/2,clocks[3])-1e-11 <= control <= clocks[0]+1e-11, "taper control")
    last = clocks
close(last[3], 0.4111586, 1e-6)
with (p/"prime_window.csv").open() as f, open("results/prime_window.csv") as ref:
    windows = list(csv.DictReader(f))
    expected = list(csv.DictReader(ref))
check(len(windows)==len(expected)==11, "wrong number of prime windows")
for j,(row,ref) in enumerate(zip(windows,expected)):
    count = int(row["count"])
    check(count==2**j, "unexpected prime count")
    for key in row:
        close(float(row[key]),float(ref[key]),2e-7)
    close(float(row["s"]),count*math.log(4),1e-7)
    close(float(row["loss_per_gate"]),float(row["minus_log_mean"])/count,1e-7)
    close(float(row["limit_per_gate"]),math.log(4),1e-7)
    close(float(row["long_run_loss_per_gate"]),math.log(2),1e-7)
    check(0<=float(row["one_active_loss"])<=float(row["minus_log_mean"]), "switched gate comparison")
    check(0<=float(row["quadrature_change"])<0.001,"window quadrature instability")
with (p / "window_density.csv").open() as inp:
    density = list(csv.DictReader(inp))
check(len(density) == 15, "missing density trials")
for i, row in enumerate(density):
    d = int(row["low_count"])
    B = float(row["budget"])
    check(d == 2**(i//5) and B == 32*2**(i%5), "wrong trial")
    count = int(row["pool"])
    H = float(row["effective_pool"])
    f = float(row["low_fraction"])
    upper = float(row["upper_fraction"])
    check(0 < f <= upper <= 1 and H > count > 2*d, "bad fraction or pool")
    close(math.log(upper), min(0, (d*(2*math.log(H/d)+math.log(4))-B)/(2*d+1)), 2e-8)
    close(-math.log(f)/B, float(row["observed_exponent"]), 1e-9)
    close(1/(2*d+1), float(row["limiting_exponent"]), 1e-9)
    close(float(row["progress_ratio"]), 1, 2e-8)
    check(0 < float(row["late_ratio_bound"]) < 1e-12, "excess late progress")
    # Independent check using the leading small-angle term on short windows.
    if B >= 256:
        k = math.prod((math.log(q)/2)**2 for q in [2,3,5,7][:d])
        close(math.log(f*0.36), (-B+math.log(0.36*(2*d+1)/k))/(2*d+1), 1e-9)
prime_rows=(p/"prime_time.txt").read_text().splitlines()
primes=[2,3,5,7,11,13,17,19]
for n in range(1,9):
    count,period,mean,v,peak,low=map(float,prime_rows[n].split())
    roots=[math.sqrt(q-1) for q in primes[:n]]
    check(count==n and period==math.prod(primes[:n]),"prime cycle length")
    close(mean,0)
    close(v,1/n)
    close(peak,sum(roots)/n)
    close(low,1-sum(1/r for r in roots)/(2*n))
for k,row in zip(range(4,21,4),prime_rows[-5:]):
    bound,t,u=map(int,row.split())
    check(k==bound and u>t and all(u%i==t%i for i in range(1,k+1)),"residue replica")
echo=(p/"timing_echo.txt").read_text().splitlines()
for row,expected in zip(echo[2:6],[("echo",200000,12,12),("repeat",200000,3,3),
                                  ("no_kick",200000,0,0),("small",1000,2,1)]):
    name,d,n,r,raw,log=row.split()
    check((name,int(n),int(raw),int(log))==expected and int(d)==12,"echo control")
    check(2*(int(r)-1)**2<14*int(n)<=2*int(r)**2,"echo count radius")
for row in echo[-4:]:
    m,x=map(float,row.split())
    close(1/m,x,1e-8)
check((p/"timing_counts.txt").read_text().splitlines()[1].split()[1:]==echo[2].split()[1:],
      "echo CSV replay")
for name,m in [("timing_echo",12),("timing_repeat",3)]:
    with (p/(name+".csv")).open() as fp:
        rows=[tuple(map(int,r.values())) for r in csv.DictReader(fp)]
    check([(i,j) for i,j,*_ in rows]==[(i,j) for i in range(12) for j in range(12)],
          "delay grid indexing")
    for i,j,a,b,n in rows:
        g=int((i-j)%m==0)
        check(n==200000 and 0<a<n and 0<b<n,"invalid echo counts")
        close(a/n,1.25**(-3.76+2*g),.008)
        close(b/n,1.25**(-3.76-2*g),.008)
with (p/"timing_faces.csv").open() as fp:
    faces=[tuple(map(int,r.values())) for r in csv.DictReader(fp)]
check(len(faces)==len({row[:4] for row in faces})==294,"boundary grid")
passed=0
for x,y,z,j,a,b,n in faces:
    check(max(abs(x),abs(y),abs(z))==2 and 0<=j<3 and n==40000 and
          0<a<n and 0<b<n,"boundary grid counts")
    v=(x,y,z)[j]
    close(a/n,1.25**(-3.76+v/2),.014)
    close(b/n,1.25**(-3.76-v/2),.014)
    if abs(v)==2:
        high,low=(a,b) if v>0 else (b,a)
        check(low>548 and 3*(high-548)>4*(low+548),"face certificate")
        passed+=1
check(passed==150 and "radius=548 passed=150/150" in (p/"timing_faces.txt").read_text(),
      "opposite faces")
plot=ET.parse(p/"timing_echo.svg")
check(len(plot.findall(".//{http://www.w3.org/2000/svg}polyline"))==6,"missing delay curves")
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
