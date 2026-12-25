"""Run one release executable on a manifest of immutable inputs.
Requires Linux x86-64, perf, and a directory containing the exports.
Use --functional on machines which lack hardware counters.
Checksums and result logging are outside the measured process.
"""
from pathlib import Path
import argparse, csv, hashlib, os, re, subprocess as sp, tempfile

def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs',type=Path)
    parser.add_argument('--checker',type=Path,default=Path('target/bee-lean'))
    parser.add_argument('--output',type=Path,default=Path('measured.csv'))
    parser.add_argument('--functional',action='store_true')
    parser.add_argument('--test',action='append')
    parser.add_argument('--qemu',type=Path,help='qemu-x86_64 with plugin support')
    parser.add_argument('--sysroot',type=Path,help='guest x86-64 library directory')
    parser.add_argument('--plugin',type=Path,help='compiled counter.c')
    args=parser.parse_args()
    if args.qemu and not (args.sysroot and (args.plugin or args.functional)):
        parser.error('use --qemu with --sysroot and --plugin unless --functional')
    if not args.qemu and (args.sysroot or args.plugin):
        parser.error('use --sysroot and --plugin with --qemu')
    base=Path(__file__).resolve().parent
    with (base/'inputs.csv').open() as f:
        cases=list(csv.DictReader(f))
    if args.test:
        wanted=set(args.test)
        cases=[r for r in cases if r['test'] in wanted]
        missing=wanted-{r['test'] for r in cases}
        if missing: parser.error('unknown inputs '+repr(missing))
    index={}
    for p in args.inputs.rglob('*.ndjson'):
        index.setdefault(p.name,[]).append(p)
    confirmed={}
    for r in cases:
        for path in index.get(Path(r['test']).name+'.ndjson',[]):
            if path.stat().st_size==int(r['bytes']) and sha(path)==r['sha256']:
                confirmed[r['test']]=path
                break
        if r['test'] not in confirmed: parser.error('missing export with expected digest for '+r['test'])
    checker=args.checker.resolve(strict=True)
    identity=sha(checker)
    errors=0
    with tempfile.TemporaryDirectory() as d, args.output.open('x') as out:
        w=csv.writer(out)
        w.writerow(['test','sha256','outcome','exit','instructions','rss_kib','binary_sha256'])
        for r in cases:
            name=r['test']
            path=confirmed[name]
            count=''
            rss=''
            command=[str(checker),str(path)]
            if args.qemu:
                command=[str(args.qemu),'-cpu','max','-L',str(args.sysroot)]+(
                    [] if args.functional else ['-plugin',str(args.plugin.resolve())])+command
            elif not args.functional:
                perf=Path(d)/'perf.stat'
                peak=Path(d)/'time.txt'
                # Both tools observe the same execution. Only the checker
                # is counted by perf. time also accounts for perf itself.
                command=['/usr/bin/time','-f','%M','-o',str(peak),
                    'perf','stat','-o',str(perf),'-x',';','-e','instructions','--',*command]
            p=sp.run(command,capture_output=True,env={**os.environ,'LC_ALL':'C'})
            if args.qemu and not args.functional:
                matches=re.findall(rb'^guest_insns=(\d+)$',p.stderr,re.M)
                if len(matches)!=1 or int(matches[0])==0:
                    raise SystemExit('missing QEMU guest counter on '+name)
                count=int(matches[0])
            elif not args.functional:
                matches=re.findall(r'^(\d+);[^;]*;instructions(?:[:/][^;]*)?;',perf.read_text(),re.M)
                if len(matches)!=1 or int(matches[0])==0:
                    raise SystemExit('missing instruction counter on '+name+' '+p.stderr[-300:].decode(errors='replace'))
                count=int(matches[0]);rss=int(peak.read_text().splitlines()[-1])
            ok=p.returncode in {'reject':[1],'accept':[0],'either':[0,1]}[r['outcome']]
            ok=ok and b'AUDIT:' not in p.stderr
            if not ok:
                errors+=1
                print('FAIL',name,p.returncode,p.stderr[-256:])
            if count:
                print(name,count,"guest instructions" if args.qemu else "perf instructions",flush=True)
            w.writerow([name,r['sha256'],r['outcome'],p.returncode,count,rss,identity])
            out.flush()
    if sha(checker)!=identity: raise SystemExit('binary changed during measurement')
    print(len(cases)-errors,'of',len(cases),'passed')
    if errors:raise SystemExit(1)
if __name__=='__main__':main()
