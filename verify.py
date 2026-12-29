"""Check the distributed bytes and recorded evidence without rebuilding."""
from pathlib import Path
from hashlib import sha256
import json,re
if not __debug__:
    raise SystemExit("Run Python with assertions enabled.")
root=Path(__file__).resolve().parent
files={}
for row in (root/'SHA256SUMS').read_text(encoding="utf-8").splitlines():
    digest,name=row.split('  ',1)
    p=(root/name).resolve()
    assert p.is_relative_to(root) and name not in files
    assert sha256(p.read_bytes()).hexdigest()==digest, name
    files[name]=digest
expected={'MovingDisk':7,'OrderProfile':6,'ScaleAverage':4,'TensorSupport':15,'PrimeCharacter':7,'PrimeTransfer':4,'Recovery':8,'SharpComparison':5}
log=(root/'evidence/lean.txt').read_text(encoding="utf-8")
assert "Lean (version 4.34.1" in log
assert "Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612" in log
for name,count in expected.items():
    src='lean/'+name+'.lean'
    assert files[src]+'  '+name+'.lean' in log
    reports=re.findall(r'^#print axioms (\w+)',(root/src).read_text(encoding="utf-8"),re.M)
    assert len(reports)==count
    for report in reports:
        assert "."+report+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in log, report
assert log.count("depends on axioms:")==sum(expected.values())
kernel=(root/'evidence/kernel.txt').read_text(encoding="utf-8")
assert kernel.startswith("\n".join(log.splitlines()[:2])+"\n")
assert kernel.endswith('exit code 0\n')
assert sorted(re.findall(r"^replaying PrimeDrafts\.(\w+)$",kernel,re.M))==sorted(expected)
assert sorted((p.stem for p in (root/'lean').glob('*.lean')))==sorted(expected)
for f in ('numerical','extensions','review'):
    assert json.loads((root/('evidence/'+f+'.json')).read_text(encoding='utf-8'))
assert len([p for p in files if p.endswith('.pdf')])==1
print(f'{len(files)} digests and {sum(expected.values())} recorded Lean reports verified. Checked kernel log for {len(expected)} modules. No proofs rerun.')
