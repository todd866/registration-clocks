"""Finite differences of quiet proportions, balanced over all other bits."""
from pathlib import Path
import sys

path = Path(sys.argv[1] if len(sys.argv)>1 else "out")
lines = (path/"competition.txt").read_text().splitlines()
start = next(i for i, line in enumerate(lines) if line.startswith("pattern ")) + 1
rows = [line.split() for line in lines[start:start+8]]
if [r[0] for r in rows] != [format(i,"03b") for i in range(8)]:
    raise ValueError("expected the eight preparations in binary order")
prob = [list(map(float,r[1:4])) for r in rows]
if not all(0<=x<=1 for p in prob for x in p):
    raise ValueError("invalid quiet proportions")
print("Synthetic cohort contrasts from the eight rounded probability rows.")
print("Rows are probes. Column j is the change for bit j, 1 minus 0,")
print("averaged across the four settings of the other bits.")
print("probe    bit 1       bit 2       bit 3       diagonal margin")
for i in range(3):
    row = []
    for j in range(3):
        mask = 1 << j
        row.append(sum(prob[b|mask][i]-prob[b][i] for b in range(8) if not b&mask)/4)
    margin = abs(row[i])-sum(abs(v) for j,v in enumerate(row) if j!=i)
    print(f"{2*i+1:3}   " + "  ".join(f"{v:+.7f}" for v in row) + f"     {margin:+.7f}")
print("Descriptive finite differences only. No correction for sampling error.")
