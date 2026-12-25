"""Run one independent checker command on every generated frontier case."""
import csv, subprocess, sys, hashlib, re
from collections import Counter
from pathlib import Path
if len(sys.argv)<3: raise SystemExit('usage: check-cases.py OUTPUT COMMAND [ARGS...]')
root=Path(__file__).resolve().parent
rows=list(csv.DictReader((root/'frontier-cases.csv').open()))
if len(rows)!=592 or len({r['sha256'] for r in rows})!=592: raise SystemExit('invalid case list')
counts=Counter()
observed=0
with Path(sys.argv[1]).open('x') as out:
    wr=csv.writer(out)
    wr.writerow(['file','sha256','expected','exit','congruences'])
    for row in rows:
        f=root/'frontier-inputs'/row['file']
        if hashlib.sha256(f.read_bytes()).hexdigest()!=row['sha256']:raise SystemExit('digest changed')
        result=subprocess.run([*sys.argv[2:],str(f)],capture_output=True,timeout=60)
        found=re.search(rb'checked congruences=(\d+)',result.stderr)
        n=int(found[1]) if found else ''
        observed+=n or 0
        counts[(int(row['expected']),result.returncode)]+=1
        wr.writerow([row['file'],row['sha256'],row['expected'],result.returncode,n])
        out.flush()
        if result.returncode!=int(row['expected']) or b'AUDIT:' in result.stderr:
            print(row['file'],row['expected'],result.returncode,result.stderr[-220:],flush=True)
print(len(rows),counts,'checked congruences',observed)
if counts!={(0,0):296,(1,1):296}:raise SystemExit(1)
