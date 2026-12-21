"""From this folder run python3 reproduce.py with SymPy installed."""
import subprocess
import os
import sys
from pathlib import Path
import sympy
root = Path(__file__).resolve().parent
scripts = ('work/referee_check.py', 'work/rubin_silverberg_check.py','work/integer_examples.py',
           'attachments/check_twists.py', 'attachments/check_family.py',
           'comparison/compare_RS.py')
env = os.environ.copy()
env.pop('PYTHONOPTIMIZE',None)
for name in scripts:
    print('\n',name,flush=True)
    subprocess.run([sys.executable,'-B',root/name],check=True,env=env)
sys.path.insert(0,str(root/'attachments'))
import check_twists as tw
print('\nIntegral determinants of the indicated minors in the original checker')
for flip in [0,1]:
    A=sum([tw.equations(p,flip) for p in tw.basis],[])
    rows=A[:16]+[A[17]]
    cols=[3,4]+list(range(7,22))
    det=sympy.Matrix([[(x >> i)&1 for i in cols] for x in rows]).det()
    assert det==3
    print('flip',flip,'determinant',det)
