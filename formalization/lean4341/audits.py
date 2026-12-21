"""Apply the Lean 4.34.1 compatibility patch to the existing audit modules."""
from pathlib import Path
import hashlib
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ORIGINAL = "6b3377f0811d8ef54a97c7fa333bc2edbfb49f508e5c47b97cd33d7ede2efa5d"
PORTED = "15ce616b6423469ea474e297ca84c67fb553036f75835425b72243a5e090dedf"
MODULES = """FiniteCupAudit GramAudit LocalPower MarkedSwitch NormalizedSwitch PowerNorm
PrimePowerSwitch PrimitiveCoefficient PrimitiveFrame PrimitiveInput PrimitiveQuotient
PrimitiveTower SelmerAudit SwitchDifference""".split()


def verify(root, expected):
    digest = hashlib.sha256()
    for module in sorted(MODULES):
        name = module + ".lean"
        digest.update(name.encode() + b"\0" + hashlib.sha256((root/name).read_bytes()).digest())
    if digest.hexdigest() != expected:
        raise ValueError(f"Unexpected audit sources under {root}. Preserve any local edits.")


def materialize_audits():
    src = HERE.parent/"selmer-audits"
    out = HERE/"audit-port"
    if not out.exists():
        verify(src, ORIGINAL)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for module in MODULES:
                name = module + ".lean"
                shutil.copyfile(src/name, root/name)
            subprocess.run(["git", "apply", "--no-index", "--whitespace=error",
                            str(HERE/"Extensions.patch")], cwd=root, check=True)
            verify(root, PORTED)
            shutil.copytree(root, out)
    verify(out, PORTED)
    print("Verified 14 ported Selmer audit modules")


if __name__ == "__main__":
    materialize_audits()
