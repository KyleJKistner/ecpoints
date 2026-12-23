"""Verify the six revisions against both their exact 05 origins and their active source bytes.

The original three Lean audit scripts, origin checker, assembly locks, upstream
locks, project configuration, target theorem and all other sources stay pinned
to 05. Only the six named input proofs have different Lean source hashes.
"""
from pathlib import Path
from hashlib import sha256
import difflib, json, re, runpy, sys

if not __debug__:
    raise RuntimeError('Source checking requires Python assertions.')
BASE_ARCHIVE='cfa1293fdc9273e145b7ab3f31387d75cde3e27e2b5de35ab473ab46714d1d3e'
BASE_INDEX='04a10295c50e0423b38a053d54de021d61c7b509a148453dab91c1e056d6fde8'
BASE_VERIFIER='17aac2da2177e8b0cb3fb5ea572705d88e8f43fa22c42e71fd778d5d069ad08e'
BASE_SNAPSHOT='df84bd1e6c730c696e06f9a787be82294a41513af811aefd15cc254f553edc27'
PATCH='798703e2589c68387baa4bacab7dc26d28e83c04691c39f68b9aec6e6fb82ea6'
REVISED_SNAPSHOT='a985b83235f56174be994c0c349673bfdeac63673cc41e009e5f7c00f87799cd'
FILES={'OAI/NumberTheory/Transcendence/'+s+'.lean' for s in (
    'Deep/Absolute/PPProjective','Deep/Frob/RelayEval','Deep/Relative/ChartModel',
    'Deep/Relative/Reflect','Geo/Deligne/MixedLog','Geo/Katz/Fiber')}
EXTRAS={'BaseVerifier.txt','Revision.json','Revision.patch','verify_changes.py'}
TRACES={'vendor/proofwidgets/widget/js/lake.trace',
        'vendor/proofwidgets/widget/package-lock.json.trace'}

def sha(data):
    return sha256(data).hexdigest()

def load(base,name):
    p=base/name
    assert base in p.parents and p.resolve()==p and p.is_file(),p
    return p.read_bytes()

def revised_verifier(old):
    """Specify the entire change to the parent verifier, limited to provenance and a checked build output."""
    assert sha(old)==BASE_VERIFIER
    text=old.decode()
    edits=[
        ("def snapshot():", "def snapshot(*, after_build=False):"),
        ("        assert not others,sorted(others)[:10]",
         "        if base==root and after_build:\n"
         "            cache='vendor/proofwidgets/widget/package-lock.json.hash'\n"
         "            assert others=={cache},('unexpected build outputs',sorted(others)[:10])\n"
         "            assert sha(base/cache)=='971a4e08a78d3b185902cde49867376deb03135a517d4380eb1cb6604cfcb38b',cache\n"
         "            note('Checked the exact Lake-generated ProofWidgets package-lock hash.')\n"
         "        else:\n"
         "            assert not others,sorted(others)[:10]"),
        ("    assert mods==snapshot()\n",
         "    assert mods==snapshot(after_build=True)\n"),
        ("    assert snapshot()==mods\n",
         "    assert snapshot(after_build=True)==mods\n"),
        ("\nassert snapshot()==mods\n",
         "\nassert snapshot(after_build=True)==mods\n"),
        ("    check=[]\n", "    check=[]\n"
         "    revisions=json.loads((d/'Revision.json').read_text())['files']\n"),
        ("            data=(root/p).read_bytes()\n",
         "            data=(root/p).read_bytes()\n"
         "            if p in revisions:\n"
         "                assert hashlib.sha256(data).hexdigest()==revisions[p]['revised_sha256'],p\n"
         "                data=revisions[p]['original'].encode()\n"),
        ("    subprocess.run([sys.executable,'-IB',str(d/'verify_origins.py'),str(root)],check=True)",
         "    subprocess.run([sys.executable,'-IB',str(d/'verify_changes.py'),str(root)],check=True)"),
        ("'OpenAI Git blobs.'","'OpenAI Git origins, including',len(revisions),'revised files.'")]
    for old_text,new_text in edits:
        assert text.count(old_text)==1
        text=text.replace(old_text,new_text)
    return text.encode()

def check_tree(root,files):
    """Recompute the LeanBuild source capture from indexed bytes and executable bits."""
    assert {n for n in files if n.endswith('.trace')}==TRACES
    tree={}
    for source,h in files.items():
        data=load(root,source)
        assert sha(data)==h,source
        if source in TRACES:
            continue
        entry=tree
        for component in Path(source).parts[:-1]:
            entry=entry.setdefault(component,{})
        entry[Path(source).name]=[len(data),bool((root/source).stat().st_mode&0o111),h]
    digest=sha256(b'LeanBuild-source-tree-v1\n')
    def append(row):
        digest.update(json.dumps(row,ensure_ascii=True,separators=(',',':')).encode()+b'\n')
    def walk(folder,prefix=''):
        append(['D',prefix])
        for name,obj in sorted(folder.items()):
            path=prefix+'/'+name if prefix else name
            if isinstance(obj,dict):walk(obj,path)
            else:append(['F',path,*obj])
    walk(tree)
    assert digest.hexdigest()==REVISED_SNAPSHOT,digest.hexdigest()

def check(root):
    d=Path(__file__).resolve().parent
    pkg=d.parent
    assert root==pkg/'Project'
    info=json.loads(load(d,'Revision.json'))
    assert info['base_index']==BASE_INDEX and info['base_archive']==BASE_ARCHIVE
    assert info['base_snapshot']==BASE_SNAPSHOT and info['base_verifier']==BASE_VERIFIER
    assert info['patch_sha256']==PATCH and info['files'].keys()==FILES
    orig_verifier=load(d,'BaseVerifier.txt')
    assert revised_verifier(orig_verifier)==load(pkg,'verify.py')
    index=json.loads(load(pkg,'SourceIndex.json'))
    assert index['snapshot']==REVISED_SNAPSHOT
    assert index['verifier']==sha(load(pkg,'verify.py'))
    for name,h in index['checks'].items():assert sha(load(d,name))==h,name
    check_tree(root,index['sources'])
    old_index=dict(snapshot=BASE_SNAPSHOT,verifier=BASE_VERIFIER,
                   sources=index['sources'].copy(),checks=index['checks'].copy())
    for name in EXTRAS:del old_index['checks'][name]
    original={}
    diff=[]
    headers=r'^(?:(?:private|public|meta|all)\s+)*import\s+.*$'
    for path,item in sorted(info['files'].items()):
        before=item['original'].encode()
        after=load(root,path)
        assert before!=after
        assert sha(before)==item['original_sha256']
        assert sha(after)==item['revised_sha256']==index['sources'][path]
        assert re.findall(headers,before.decode(),re.M)==re.findall(headers,after.decode(),re.M)
        assert not re.search(rb'\b(sorry|admit|axiom|unsafe|opaque|run_cmd|native_decide|implemented_by|extern)\b',after)
        diff.extend(difflib.unified_diff(before.decode().splitlines(True),after.decode().splitlines(True),
                                         'a/'+path,'b/'+path))
        old_index['sources'][path]=sha(before)
        original[path]=before
    delta=''.join(diff).encode()
    assert sha(delta)==PATCH and delta==load(d,'Revision.patch')
    assert sha((json.dumps(old_index,indent=2,sort_keys=True)+'\n').encode())==BASE_INDEX
    for base,lock in [(root,'OAI.lock'),(d,'AssemblyOpenAI.lock')]:
        members={row.split()[2] for row in load(base,lock).decode().splitlines()
                 if row.strip() and not row.startswith('#')}
        assert FILES<=members
    # The assembly provenance check still reads each original Git blob. Every
    # edited file has a separately checked working copy with identical imports.
    def upstream(name):
        if name in original:return original[name]
        return load(root,name)
    audit=runpy.run_path(str(d/'verify_origins.py'))
    audit['verify'](upstream)
    print('Reconstructed the 05 source index. Matched all six revised sources against the exact patch,'
          ' unchanged import lists, the original checks and the new source digest.',flush=True)
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Use python3 -IB verify_changes.py path-to-Project')
    check(Path(sys.argv[1]).resolve(strict=True))
