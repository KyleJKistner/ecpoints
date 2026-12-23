"""Validate the source index. With --rebuild, compile from scratch and replay the proof.

Use an untouched extraction for --rebuild. The independent build produces
reports in this directory and does not use any existing project objects.
"""
from pathlib import Path
from collections import Counter
import hashlib, json, os, re, sys, time, subprocess

if not __debug__:
    raise RuntimeError('Verification requires Python assertions.')
if sys.argv[1:] not in ([], ['--rebuild']):
    raise SystemExit('Use python3 -IB verify.py or python3 -IB verify.py --rebuild')
pkg=Path(__file__).resolve().parent
d=pkg/'Audit'
root=pkg/'Project'
reports=pkg/'Reports'
assert d.resolve()==d and root.resolve()==root and reports.resolve()==reports
assert d.is_dir() and root.is_dir()
def sha(p):
    assert p.is_file() and p==p.resolve(),p
    return hashlib.sha256(p.read_bytes()).hexdigest()
def note(*a):
    print(time.strftime('%Y-%m-%d %H:%M:%S UTC',time.gmtime()),*a,flush=True)
def output(name):
    p=reports/name
    assert p.parent==reports and p.resolve()==p
    return p
inventory=json.loads((pkg/'SourceIndex.json').read_text())
digest=inventory['snapshot']
assert re.fullmatch('[a-f0-9]{64}',digest)
assert sha(Path(__file__).resolve())==inventory['verifier']
expected=inventory['sources']
checks=inventory['checks']
def snapshot(*, after_build=False):
    for base,items in [(root,expected),(d,checks)]:
        for q,h in items.items():
            assert base in (base/q).parents and (base/q).resolve()==base/q
            assert sha(base/q)==h,q
        others=set()
        for parent,dirs,files in os.walk(base):
            folder=Path(parent)
            assert not any((folder/n).is_symlink() for n in dirs+files)
            dirs[:]=[n for n in dirs if n!='.lake']
            for n in files:
                q=str((folder/n).relative_to(base))
                if q not in items:others.add(q)
        if base==root and after_build:
            cache='vendor/proofwidgets/widget/package-lock.json.hash'
            assert others=={cache},('unexpected build outputs',sorted(others)[:10])
            assert sha(base/cache)=='971a4e08a78d3b185902cde49867376deb03135a517d4380eb1cb6604cfcb38b',cache
            note('Checked the exact Lake-generated ProofWidgets package-lock hash.')
        else:
            assert not others,sorted(others)[:10]
    mods=sorted(q[:-5].replace('/','.') for q in expected if q.endswith('.lean') and not q.startswith('vendor/'))
    assert 'MRField' in mods and 'MRField.QuestionAnswer' in mods
    assert 'MRField.Release.MRGeometry.LayerActual' in mods and 'MRField.Sha' not in mods
    assert not any(re.search(r'\b(sorry|admit|axiom|unsafe|opaque|run_cmd|native_decide|implemented_by|extern)\b',(root/q).read_text()) for q in expected if q.startswith('MR') and q.endswith('.lean'))
    note('Source files match the index for tree',digest,'with',len(mods),'Lean modules before vendor libraries.')
    return mods
def require_fresh():
    assert not any(p.name=='.lake' or p.suffix in {'.olean','.ilean','.ir','.o','.so','.dylib','.dll','.a'} for p in root.rglob('*'))
def inspect():
    mods=snapshot()
    pins=json.loads((root/'pins.json').read_text())
    for dep,meta in pins.items():
        prefix='vendor/'+dep+'/'
        hashes={n[len(prefix):]:h for n,h in expected.items() if n.startswith(prefix) and n!='vendor/proofwidgets/verify.toml'}
        assert len(hashes)==meta['sources'],(dep,len(hashes))
        assert hashlib.sha256(json.dumps(hashes,sort_keys=True).encode()).hexdigest()==meta['source_sha256'],dep
    check=[]
    revisions=json.loads((d/'Revision.json').read_text())['files']
    for lock in ('OAI.lock','ShaAV.lock','ERH.lock'):
        for row in (root/lock).read_text().splitlines():
            if not row or row.startswith('#'):
                continue
            b,h,p=row.split()
            data=(root/p).read_bytes()
            if p in revisions:
                assert hashlib.sha256(data).hexdigest()==revisions[p]['revised_sha256'],p
                data=revisions[p]['original'].encode()
            assert hashlib.sha256(data).hexdigest()==h
            assert hashlib.sha1(b'blob %d\0'%len(data)+data).hexdigest()==b
            check.append(p[:-5].replace('/','.'))
    assert sorted(check)==[m for m in mods if m.startswith('OAI.')]
    assert len(check)==len(set(check))
    subprocess.run([sys.executable,'-IB',str(d/'verify_changes.py'),str(root)],check=True)
    assert all((root/f).is_file() for f in ('Xu-NOTICE.txt','Xu-LICENSE.txt','Xu-SOURCE.txt'))
    selected={str(p.relative_to(root)) for p in (root/'MRField/Release/MRGeometry/Selected').rglob('*.lean')}
    if selected:
        records=json.loads((root/'Adapted.json').read_text())
        assert records['revision']=='25d68c071b4859f800ddbe07a3d51f37830104d2'
        assert records['omitted']==['trunc_preserves','rg_toTrunc_cut','snTruncate_zero']
        assert len(selected)==11 and selected|{'MRField/Release/MRGeometry/Arch.lean','MRField/Release/MRGeometry/Assembly.lean'}==records['files'].keys()
        for k,v in records['files'].items():
            assert sha(root/k)==v['selected_sha256']
            if k in selected:
                assert v['original_path'].startswith('OAI/') and not (root/v['original_path']).exists()
        assert (root/'Adapted-SOURCE.txt').is_file()
    xr={}
    for row in (root/'Xu.lock').read_text().splitlines():
        b,h,p=row.split()
        assert p.startswith('MRField/Release/MRGeometry/Xu/') and re.fullmatch('[0-9a-f]{40}',b)
        assert p not in xr and sha(root/p)==h
        xr[p]=b
    assert xr and set(xr)=={str(p.relative_to(root)) for p in (root/'MRField/Release/MRGeometry/Xu').rglob('*.lean')}
    assert {'MRField.QuestionAnswer','MRField.LayerConclusion','MRField.Release.MRGeometry.LayerActual'}<=set(mods)
    assert 'MRField.Sha' not in mods
    m=json.loads((root/'lake-manifest.json').read_text())
    assert set(pins)=={p['name'] for p in m['packages']}
    for p in m['packages']:
        assert p['type']=='path' and p['dir']=='vendor/'+p['name']
        p['dir']=str(root/p['dir'])
        if p['name']=='proofwidgets':
            assert p['configFile']=='verify.toml'
            p['configFile']='lakefile.lean'
    note('Checked',len(pins),'pinned libraries and',len(check),'OpenAI Git origins, including',len(revisions),'revised files.')
    return mods,dict(version=m['version'],packages=m['packages'])
launcher=Path.home()/'Documents/Codex/LeanBuild/lean_build.py'
def command(args):
    if launcher.is_file():
        return [sys.executable,'-IB',str(launcher),'--low-priority','--tool','lake',*args]
    return ['lake',*args]
def invoke(args,name):
    env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_','DYLD_'))}
    env.update(LAKE_NO_CACHE='1',LAKE_ARTIFACT_CACHE='false',
               LAKE_CACHE_DIR=str(root/'.lake/no-cache'),LAKE_CONFIG=str(root/'.lake/no-config.toml'),
               GIT_ALLOW_PROTOCOL='',GIT_NO_LAZY_FETCH='1',GIT_TERMINAL_PROMPT='0')
    cmd=command(['--packages='+str(output('overrides.json')),*args])
    note('Starting',name,'in',root)
    with output(name+'.log').open('x') as f:
        subprocess.run(cmd,cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,check=True)
    text=output(name+'.log').read_text()
    assert not re.search(r"sorryAx|uses .?sorry|error:|unknown declaration|unsolved goals",text)
    note('Completed',name)
    return text
def coverage():
    mods=json.loads(output('modules.json').read_text())
    lib=root/'.lake/build/lib/lean'
    objects=sorted(str(p.relative_to(lib))[:-6].replace('/','.') for p in lib.rglob('*.olean'))
    assert mods==objects,sorted(set(mods).symmetric_difference(objects))[:10]
    note('Complete object coverage for',len(mods),'modules.')
    return mods

def goal_paths(entries):
    from collections import deque
    start='MRField.mazurRubinQuestionA'
    targets={'MRField.answer','MRField.RealCutoff.explicit_limit',
             'MRGeometry.Layer.constituents',
             'MRField.Sampling.question_of_constituents','MRField.Sampling.resolve',
             'MRField.Sampling.question_of_layers','QAProbe.Window.sample_at','QAProbe.Window.old_at',
             'MRField.condIdeal','MRField.Cond.depth','MRField.Arch.idele',
             'MRField.RealCutoff.unchanged_eq','MRField.rank_criterion','MRField.separation',
             'MRField.Change.finite_ker','MRField.Change.all_finite',
             'MRField.Change.selmer_zero_on_inertia','MRScout.Residual.reciprocity',
             'MRField.Character.depth_le','MRField.Character.exists_primitive','MRField.marking'}
    edges={}
    for r in entries:
        edges.setdefault(r['name'],set()).update(r['refs'])
    if 'MRGeometry.Single.constituents' in edges:
        targets.update({'MRGeometry.Single.constituents','MRGeometry.Single.realized','MRGeometry.Single.marked_frame','MRGeometry.Direct.input','MRGeometry.Direct.all_layers','MRGeometry.Direct.prepare','MRGeometry.TateAction.result'})
    elif 'MRGeometry.Layer.available' in edges:targets.add('MRGeometry.Layer.available')
    assert start in edges
    parent={start:None}
    todo=deque([start])
    while todo:
        key=todo.popleft()
        for n in sorted(edges.get(key,())):
            if n not in parent:
                parent[n]=key
                todo.append(n)
    assert 'MRField.Models.sha_finite' not in edges, 'Unexpected global finiteness dependency'
    assert 'MRField.Models.sha_finite' not in parent
    found={}
    for k in sorted(targets):
        if k not in parent:continue
        seq=[]
        while k is not None:
            seq.append(k)
            k=parent[k]
        found[seq[0]]=seq[::-1]
    assert targets==found.keys(),targets-found.keys()
    output('goal-paths.json').write_text(json.dumps(dict(root=start,paths=found,
        reachable=len(parent)),indent=2,sort_keys=True)+'\n')
    note('Checked declaration paths from the stated theorem to',len(found),'required inputs.')

def goal():
    coverage()
    txt=invoke(['env','lean',str(d/'GoalFull.lean')],'statement')
    assert '@CheckQuestionA.point_stability' in txt and '@MRField.mazurRubinQuestionA' in txt
    assert '@CheckQuestionA.norm_points' in txt and 'CheckQuestionA.byNorm' in txt
    assert '@CheckQuestionA.over_base_points' in txt and 'CheckQuestionA.overBase' in txt
    assert '@CheckQuestionA.ordered_points' in txt and 'Monotone' in txt and 'Finset.range' in txt
    assert '@CheckQuestionA.scheme_points' in txt and 'SAV.specMap' in txt and 'CategoryTheory.GrpObj' in txt
    assert not re.search(r'ConstituentsAt|supply|TateInput|MRGeometry|sorryAx',txt)
    for name in ('point_stability','denominator','finite_family','count_diverges','many','stable_count','allCharacters_eq','full_conductor','scheme_points','same_field','class_representative','points_descend','points_invariant','total_doubling','field_doubling','ordered_of_limit','ordered_points_of_answer','exists_ordered','ordered_points','ground_norm','ground_lcm','overBase_eq','over_base_points','byNorm_eq','norm_points'):
        item=re.search(r"^'CheckQuestionA\."+name+r"' depends on axioms:\s*\[([^\]]+)\]",txt,re.M)
        assert item and set(item.group(1).replace(',',' ').split())<={'propext','Quot.sound','Classical.choice'},name
    for name in ('divides','least_common_multiple','cutoff','positive'):
        item=re.search(r"^'MRField\.Whole\."+name+r"' depends on axioms:\s*\[([^\]]+)\]",txt,re.M)
        assert item and set(item.group(1).replace(',',' ').split())<={'propext','Quot.sound','Classical.choice'},name
    for name in ('fixing', 'field_eq', 'norm_kernel', 'kernel', 'depth', 'infinity', 'represents_iff', 'unique', 'bound_iff'):
        item=re.search(r"^'MRField\.NormTest\."+name+r"' depends on axioms:\s*\[([^\]]+)\]",txt,re.M)
        assert item and set(item.group(1).replace(',',' ').split())<={'propext','Quot.sound','Classical.choice'},name
    note('Checked point stability, unique field representatives, norm subgroup, conductor in the ring of integers of the original base, finite counts, divergence of both counts and arbitrary tie breaking.',sha(d/'GoalFull.lean'))

def audit():
    mods=coverage()
    assert mods==snapshot(after_build=True)
    wanted=[m for m in mods if m.startswith('MR')]
    replay=invoke(['env','lean','--run',str(d/'ReplayGroups.lean')],'kernel')
    assert sorted(re.findall(r'^MRSOURCE (\S+)',replay,re.M))==mods
    assert 'Kernel replay passed' in replay and 'compiler companions separately after verifying dependency isolation.' in replay
    helpers = re.findall(r'^MRHELPER (\S+) (\S+) (\S+)$',replay,re.M)
    assert 'Checked '+str(len(helpers))+' compiler companions separately' in replay
    assert all(m in wanted and aux==parent+'._unsafe_rec' for m,aux,parent in helpers)
    groups=re.findall(r'^MRGROUP \[([^\]]+)\]$',replay,re.M)
    assert len(helpers)==len(set((m,a) for m,a,b in helpers))
    assert sorted(name.strip() for group in groups for name in group.split(','))==sorted(a for _,a,_ in helpers)
    thms=re.findall(r'^MRTHM (\S+) (.+)',replay,re.M)
    assert all(m in wanted for m,n in thms)
    note('Independent kernel pass for',len(wanted),'modules and',len(thms),'theorem declarations including generated ones.')
    dep=invoke(['env','lean',str(d/'Dependencies.lean')],'dependencies')
    entries=[json.loads(s[6:]) for s in dep.splitlines() if s.startswith('MRDEP ')]
    assert all(r['kind']!='axiom' for r in entries)
    assert sorted([(r['module'],r['name']) for r in entries if r['kind']=='thm'])==sorted(thms)
    defs={(r['module'],r['name']) for r in entries if r['kind']=='def'}
    assert all((m,a) in defs and (m,b) in defs for m,a,b in helpers)
    assert {(m,a) for m,a,b in helpers}=={(m,a) for m,a in defs if a.endswith('._unsafe_rec')}
    note('Checked declaration inventory. Found',len(entries),'entries and',len(thms),'theorem declarations.')
    goal_paths(entries)
    named=sorted({n for m,n in thms if (n.startswith(('MRField.','MRChecks.','MRGeometry.','MRScout.','QAInterp.','QAProbe.','QADuality.','QACorner.','ECPoints.','Selmer.')) or (m.startswith('MRField.Release.MRGeometry.Selected.') and n.startswith('OAI.'))) and not any(x.startswith('_') for x in n.split('.')) and '«' not in n})
    path=output('Axioms.lean')
    path.write_text('import MRField\n\n'+'\n'.join('#print axioms '+'.'.join('«'+x+'»' for x in n.split('.')) for n in named)+'\n')
    out=invoke(['env','lean',str(path)],'axioms')
    checked={}
    pattern = re.compile(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.M)
    for n,values in pattern.findall(out):
        assert n not in checked, n
        ax=sorted(values.replace(',',' ').split())
        assert set(ax)<={'Classical.choice','propext','Quot.sound'},(n,ax)
        checked[n]=ax
    assert {'MRField.mazurRubinQuestionA','MRGeometry.Layer.constituents','MRField.Sampling.question_of_constituents'}<=checked.keys()
    assert set(checked)==set(named), sorted(set(checked)^set(named))[:16]
    output('axioms.json').write_text(json.dumps(checked,indent=2,sort_keys=True)+'\n')
    note('Second axiom audit for',len(checked),'publicly named theorems.')
    assert snapshot(after_build=True)==mods
    goal()
    note('Audited snapshot', digest, 'with checker',sha(Path(__file__)), 'kernel script', sha(d/'ReplayGroups.lean'), 'declaration script', sha(d/'Dependencies.lean'))

mods,overrides=inspect()
if sys.argv[1:]==[]:
    note('Source inspection only. Use --rebuild in a fresh extraction for independent verification.')
    sys.exit(0)
require_fresh()
reports.mkdir(mode=0o700)
output('modules.json').write_text(json.dumps(mods,indent=2)+'\n')
output('overrides.json').write_text(json.dumps(overrides,indent=2)+'\n')
text=invoke(['--no-cache','--rehash','--reconfigure','build'],'clean')
assert 'Build completed successfully' in text and not re.search(r'Replayed (OAI\.|MRChecks|MRField)',text)
coverage()
audit()
out=invoke(['env','leanchecker','-v','--fresh','MRField'],'fresh')
assert 'replaying MRField with --fresh' in out
assert snapshot(after_build=True)==mods
note('Independent clean build and kernel checks passed',digest)
