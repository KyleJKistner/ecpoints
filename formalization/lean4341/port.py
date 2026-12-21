"""Reconstruct the checked Lean 4.34.1 port from the unchanged Selmer sources."""
from pathlib import Path
import hashlib
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ORIGINAL = "3709ee00ecc97aeb887f6285c435745d035bd93589a5530ebb08fbe527ba3ee0"
PORTED = "8b907cb052a268a3127adcf4d0eed1f86a96901e971089cae5237c5b5ccdc8e9"


def verify(root, expected):
    files = [root/"Selmer.lean"] + sorted((root/"Selmer").rglob("*.lean"))
    digest = hashlib.sha256()
    for path in files:
        key = path.relative_to(root).as_posix()
        digest.update(key.encode() + b"\0" + hashlib.sha256(path.read_bytes()).digest())
    if len(files) != 434 or digest.hexdigest() != expected:
        raise ValueError(f"Unexpected Selmer sources under {root}. Preserve any local edits.")
    return files


def materialize():
    out = HERE/"port"
    if not out.exists():
        src = HERE.parent/"selmer"/"lean"
        files = verify(src, ORIGINAL)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/"Selmer").mkdir()
            for path in files:
                shutil.copyfile(path, root/path.relative_to(src))
            subprocess.run(["git", "apply", "--no-index", "--whitespace=error",
                            str(HERE/"Selmer.patch")], cwd=root, check=True)
            verify(root, PORTED)
            shutil.copytree(root, out)
    verify(out, PORTED)
    print("Verified 433 ported Selmer modules and the import root")


if __name__ == "__main__":
    materialize()
