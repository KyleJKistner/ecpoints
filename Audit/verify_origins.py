"""Inspect the comparison proof terms and all source adaptations.
This source audit is independent of Lean compilation and kernel replay.
"""
from pathlib import Path
import hashlib,json,re,sys
if not __debug__:raise RuntimeError('Run this checker without -O')
audit=Path(__file__).resolve().parent
def sha(raw):return hashlib.sha256(raw).hexdigest()
def blob(raw):return hashlib.sha1(b'blob %d\0'%len(raw)+raw).hexdigest()
def name(path):
    assert re.fullmatch(r'[\w/]+\.lean',path)
    return path[:-5].replace('/','.')
def read(q):
    p=audit/q
    assert p.resolve()==p and p.is_file()
    return p.read_bytes()
def fixed(q,h):
    r=read(q)
    assert sha(r)==h,q
    return r
def headers(text,remap):
    rx=r'^((?:(?:private|public|meta|all)[ \t]+)*import[ \t]+(?:all[ \t]+)?)([\w.]+)'
    return re.sub(rx,lambda m:m[1]+remap.get(m[2],m[2]),text,flags=re.M)
def import_set(text):
    return set(re.findall(r'^(?:(?:public|private|meta|all)\s+)*import\s+(?:all\s+)?(OAI\.[.\w]+)',text,re.M))
def verify(get):
    original=json.loads(fixed('ProofOrigins.json','8275fa904cc931d39e3a98fde64bf090acd9119a151c06487c9c74829ed8488d'))
    assert original['OAI']=='25d68c071b4859f800ddbe07a3d51f37830104d2'
    assert original['Xu']=='8b94b8cc9e0373a62f6c8957239a38a844401bb8'
    names=json.loads(fixed('ComparisonNames.json','ce68182aca6ddb59f7924c23edc014dc23497cf71ab0a122f0ee768a676f89a0'))
    parts=fixed('ComparisonSources.lock','db9d1e5850cd27c9de3589dca82d3e3156da579bf2ea36fbacc2b0881763e0ba')
    basis=fixed('AssemblyOpenAI.lock','0fa9b3aa67abd1e08fb1b0b81adeadee0015a9ecf92bffcddd36361443375f69')
    targets=['structureTheory','sysTheory','hodgePolar','absoluteComparison','periodBC','extraction','comparison']
    rename={v['original']:k for k,v in names.items()}
    assert len(rename)==len(names)==276
    sources=original['source']
    loaded=set()
    def recover(q,b=None,h=None):
        data=sources[q].encode()
        if b:assert blob(data)==b,q
        if h:assert sha(data)==h,q
        loaded.add(q)
        return data
    head='MRField/Release/MRGeometry/'
    assembly=get(head+'Assembly.lean').decode()
    edits=original['adaptations']
    moves={name(v[0]):name(k) for k,v in edits.items() if v[0].startswith('OAI/')}
    assert len(set(moves.values()))==len(moves)
    if moves:
        assert len(moves)==11 and len(edits)==13
        remap={new:'MRField.Release.'+new for new in moves.values()}
        remap['MRGeometry.DeRham']='MRField.Release.MRGeometry.DeRham'
        proofs=original['probes']
        undo={remap[v]:k for k,v in moves.items()}
        undo['MRField.Release.MRGeometry.DeRham']='MRGeometry.DeRham'
        assembly=headers(assembly,undo)
        for new,(path,oid,h,newhash) in edits.items():
            actual=get('MRField/Release/'+new)
            explicit_frame=False
            if path.startswith('OAI/'):
                text=recover(path,oid,h).decode()
                label='-- Adapted from OpenAI, Apache-2.0. Project import paths and audit prints for this selection.'
                if new.endswith('/PPOmegaAction.lean'):
                    start=text.index('set_option maxHeartbeats 4000000 in\nlemma trunc_preserves')
                    mid=text.index('lemma basic_preserves ')
                    start2=text.index('private lemma rg_toTrunc_cut ')
                    end=text.index('lemma snBasic_qiso ')
                    assert start<mid<start2<end
                    omitted=text[start:mid]+text[start2:end]
                    assert re.findall(r'^(?:private )?lemma (\w+)',omitted,re.M)==['trunc_preserves','rg_toTrunc_cut','snTruncate_zero']
                    text=text[:start]+text[mid:start2]+text[end:]
                    label='-- Adapted from OpenAI, Apache-2.0. Omitted two unused truncation lemmas and one helper.'
                probe=proofs[name(new)]
                assert re.fullmatch(r'OAI[.\w]+',probe)
                text=label+'\n'+text.rstrip()+'\n\n#print axioms '+probe+'\n'
            else:
                assert path in ['MRGeometry/Arch.lean','MRGeometry/Assembly.lean']
                text=headers(actual.decode(),undo)
                if path=='MRGeometry/Arch.lean' and sha(text.encode())!=h:
                    # The local frame notation is expanded to make field projections unambiguous.
                    assert sha(text.encode())=='b96b2d784384da97dc76b440f547b856c1d3b0bf03b52e3f0c3dc327f3fee9d3'
                    explicit_frame=True
                    text=text.replace('(r.sys comparisonPP K)','H').replace('variable (r : Frame A n)\n',
                        'variable (r : Frame A n)\nlocal notation "H" => r.sys comparisonPP K\n')
                assert blob(text.encode())==oid and sha(text.encode())==h
            staged=headers(text,moves)
            assert sha(staged.encode())==newhash,path
            if explicit_frame:
                staged=re.sub(r'\bH\b','(r.sys comparisonPP K)',staged.replace('local notation "H" => r.sys comparisonPP K\n',''))
                assert sha(staged.encode())=='9ba90d9e81c9fbf6b7695a0c258d379d97683d7c4539a51fc86715300f7113d0'
            assert headers(staged,remap).encode()==actual,path
    assert sha(assembly.encode())=='6ccfba64e603cf1ca7daba3a334d5aa4ab260138eed9745415d4cd607899ff6f'
    graph={}
    for row in basis.decode().splitlines():
        oid,h,q=row.split()
        raw=recover(q,oid,h) if name(q) in moves else get(q)
        assert blob(raw)==oid and sha(raw)==h,q
        assert name(q) not in graph
        graph[name(q)]=import_set(raw.decode())
    queue=list(import_set(assembly))
    reached=set()
    while queue:
        m=queue.pop()
        if m not in reached:
            queue.extend(graph[m])
            reached.add(m)
    assert len(graph)==2718 and graph.keys()==reached
    refs={}
    for row in parts.decode().splitlines():
        oid,h,q=row.split()
        text=recover(q,oid,h).decode()
        for m in re.finditer(r'(?m)^theorem (OAI\.\S+?\.assembled)(?:\.\{[^}]*\})?\s*:[\s\S]*?(?=\n\n|\Z)',text):
            if m[1] in rename:
                assert m[1] not in refs
                refs[m[1]]=name(q),m[0]
    assert refs.keys()==rename.keys()
    steps=re.findall(r'(?m)^((?:private )?theorem (\w+)(?:\.\{[^}]*\})?\s*:[\s\S]*?)(?=\n\n|\Z)',assembly)
    assert len(steps)==len(names)
    matched=set()
    pattern=r'(OAI\.[\w.]+?\.assembled)\b'
    for actual,local in steps:
        data=names[local]
        original_name=data['original']
        module,proof=refs[original_name]
        assert module==data['source'] and data['provider'] in graph
        used=re.findall(pattern,proof)
        assert used[0]==original_name and used.count(original_name)==1
        assert [rename[n] for n in used[1:]]==data['requires']
        assert set(data['requires'])<=matched
        assert ('@'+data['step']) in proof
        rebuilt=re.sub(pattern,lambda m:rename[m[1]],proof)
        if local not in targets:rebuilt='private '+rebuilt
        assert actual==rebuilt,local
        matched.add(local)
    need=set()
    queue=targets.copy()
    while queue:
        m=queue.pop()
        if m not in need:
            queue.extend(names[m]['requires'])
            need.add(m)
    assert matched==need==names.keys()
    assert re.findall(r'^#print axioms MRGeometry\.Assembly\.(\w+)',assembly,re.M)==targets
    seen=set()
    for row in get('Xu.lock').decode().splitlines():
        b,h,q=row.split()
        assert q.startswith(head+'Xu/') and q not in seen
        seen.add(q)
        origin=recover('Bridge/'+Path(q).name,b)
        raw=get(q)
        assert sha(raw)==h
        intro,body=raw.decode().split('\n',1)
        assert intro=='-- Yao Xu, Apache-2.0. Imports relocated from Bridge to MRField.Release.MRGeometry.Xu.'
        prior=origin.decode().replace('import Bridge.','import MRField.Release.MRGeometry.Xu.')
        prior=prior.replace('Finite étale groups over a separably closed field admit a constant model.',
                            'Finite étale groups over a separably closed field have a constant model.')
        assert prior.strip()==body.strip(),q
    if len(seen)==16:
        bundle=json.loads(get('Fiber.json'))
        assert bundle['repo']=='cadamcat/mumford-tate-lean' and bundle['revision']==original['Xu']
        based={'FiberDual':'TateRealizationAction','FiberMatrix':'GaloisMatrix'}
        assert set(bundle['files'])=={head+t+'.lean' for t in based}
        for local,source in based.items():
            q=head+local+'.lean'
            f=bundle['files'][q]
            b=get(q)
            assert f['sha256']==sha(b) and f['original']=='Bridge/'+source+'.lean'
            assert f['original'] in b.splitlines()[0].decode() and 'Apache-2.0' in b.splitlines()[0].decode()
            recover(f['original'],f['blob'],f['original_sha256'])
        assert sources.keys()-loaded=={'Bridge/'+s+'.lean' for s in ['IdentityComponent','GaloisBasis','Statement']}
        print('Verified source links for two new fiber proofs. The three superseded source texts appear only in the audit record.')
    else:
        assert len(seen)==21 and loaded==sources.keys(),set(sources)-loaded
    print('Matched',len(matched),'comparison proof terms for',len(targets),'results,',
          len(reached),'original imported modules,',len(moves),'relocated OpenAI sources and',
          len(seen),'Xu sources.',flush=True)
if __name__=='__main__':
    if len(sys.argv)>2:raise SystemExit('Use python3 -IB verify_origins.py [path-to-Project]')
    project=Path(sys.argv[1]).resolve(strict=True) if len(sys.argv)==2 else audit.parent/'Project'
    def load_source(q):
        p=project/q
        assert project in p.parents and p==p.resolve() and p.is_file(),p
        return p.read_bytes()
    verify(load_source)
