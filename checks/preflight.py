"""Repository alignment checks. Optional argument is a local copy of the v0.4 schema."""
import json,re,sys,tomllib
from pathlib import Path
import yaml
if not __debug__: raise RuntimeError("Enable assertions")
base=Path(__file__).resolve().parents[1]
read=lambda f:(base/f).read_text()
cfg=json.loads(read('comparator.json'))
meta=yaml.safe_load(read('formalization.yaml'))
lake=tomllib.loads(read('lakefile.toml'))
man=json.loads(read('lake-manifest.json'))
assert lake['name']==man['name'] and man['packages']==[] and 'require' not in lake
assert read('lean-toolchain').strip()=='leanprover/lean4:v4.36.0'
assert set(lake['lean_lib'][0]['roots'])=={'Challenge','Solution'}
assert cfg['challenge_module']=='Challenge' and cfg['solution_module']=='Solution'
assert meta['project']['license']=='Apache-2.0' and (base/'LICENSE').is_file()
assert len(meta['classification']['arxiv']) in (1,2)
assert 1<=len(meta['classification']['msc2020'])<=8
assert meta['version']=='v0.4'
if len(sys.argv)>1:
    import jsonschema
    schema=json.loads(Path(sys.argv[1]).read_text())
    jsonschema.Draft7Validator.check_schema(schema)
    jsonschema.Draft7Validator(schema).validate(meta)
    print("Validated metadata using the upstream v0.4 schema")
def names(m):
    s=read(m+'.lean')
    assert s.startswith('module\n') and not (base/(m+'.lean')).is_symlink()
    assert len(s.splitlines())<=10000
    assert re.findall('^(?:public )?import (.*)$',s,re.M)==['Init']
    if m=='Solution':
        assert not re.search(r'\b(axiom|sorry|admit|native_decide|sorryAx|ofReduceBool|unsafe|partial)\b',s)
    else:
        assert len(s.splitlines())<=1000 and len(s.encode())<=102400
    return ['CentralLine.'+a for a in re.findall(r'^theorem (\w+)',s,re.M)]
targets=cfg['theorem_names']
assert names('Challenge')==targets==[x['lean'] for x in meta['alignment']['statements']]
assert len(targets)==len(set(targets))==read('Challenge.lean').count('by sorry')==20
sol=names('Solution')
assert len(sol)==len(set(sol))==32 and set(targets)<=set(sol)
assert set(cfg['permitted_axioms'])==set(meta['status']['axioms'])=={'propext','Quot.sound','Classical.choice'}
logs=read('verification/axioms.log').splitlines()
assert len(logs)==len(sol)
for h,t in zip(sol,logs):
    assert t.startswith("'"+h+"' depends on axioms: [")
    assert set(t.split('[')[-1].rstrip(']').split(', '))<=set(cfg['permitted_axioms'])
for checker in ['Lean paranoid','lean4lean','nanoda','con-leche','con-ron','Lean default']:
    assert checker+' kernel accepts the solution' in read('verification/paranoid.log')
print('20 matching comparison targets, 32 Solution proofs, standard axiom lists and six local kernel verdicts')
print('Core-only Lake project, module headers, size limits and metadata alignment passed')
