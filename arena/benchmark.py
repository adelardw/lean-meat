"""Python 3.11+ with lka.py dependencies. Run on a native Linux x86-64-v3 ADX machine.
python3 benchmark.py ARENA_DIR MATHLIB_NDJSON BASELINE_DIR CANDIDATE_DIR
Both checker directories must be built and expose an executable ./run.
"""
import hashlib, json, platform, statistics, subprocess, sys, tempfile
from pathlib import Path

REV = '45589cc9cf94e5714a95c1d96b04bc58a35e8c04'
MATHLIB = '69b9d2463f562f5aef126a74b64629fe55922370edccbbf00540c9c25a46c290'

def run_pair(arena, export, original, candidate):
    import yaml, jsonschema
    from lka import run_checker_on_test
    schema = json.loads((arena/'schemas/checker.json').read_text())
    spec = yaml.safe_load(Path(__file__).with_name('lean-meat.yaml').read_text())
    jsonschema.validate(spec, schema)
    base = yaml.safe_load((arena/'checkers/bee-lean.yaml').read_text())
    test = yaml.safe_load((arena/'tests/mathlib.yaml').read_text())
    test.update(name='mathlib', file=export)
    specs = {'bee-lean':base, 'lean-meat':spec}
    counts = {k:[] for k in specs}
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for k, path in zip(specs,(original,candidate)):
            (root/k).mkdir()
            (root/k/'src').symlink_to(path, target_is_directory=True)
        for k in [*specs, *reversed(specs)]:
            row = run_checker_on_test(dict(specs[k],name=k),test,root,export.parent,root/'results')
            if row['correctness'] != 'correct' or not row.get('instructions'):
                raise SystemExit(f'Failed or no hardware count: {row}')
            counts[k].append(row['instructions'])
            row['virtual_s'] = row['instructions']/6e9
            print(json.dumps(row),flush=True)
    a,b = (statistics.mean(v) for v in counts.values())
    print(json.dumps(dict(mean_reduction_pct=100*(1-b/a))))

def main():
    if len(sys.argv)!=5: raise SystemExit(__doc__)
    arena,export,original,candidate = [Path(p).resolve(strict=True) for p in sys.argv[1:]]
    if platform.system()!='Linux' or platform.machine()!='x86_64' or ' adx ' not in Path('/proc/cpuinfo').read_text():
        raise SystemExit('Native Linux x86-64-v3 with ADX required')
    if subprocess.check_output(['git','-C',arena,'rev-parse','HEAD'],text=True).strip()!=REV:
        raise SystemExit('Arena revision mismatch')
    with export.open('rb') as f:
        if hashlib.file_digest(f,'sha256').hexdigest()!=MATHLIB:
            raise SystemExit('Mathlib SHA-256 mismatch')
    sys.path.insert(0,str(arena))
    run_pair(arena,export,original,candidate)
if __name__=='__main__': main()
