"""Build the two-prime adaptation from the four locked OpenAI sources."""
import hashlib
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "upstream/OAI/NumberTheory/Transcendence"
NAMES = {"TwoKummer.lean", "TwoCup.lean", "TwoUpper.lean", "TwoDual.lean"}


def checked(path, expected):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"Unexpected content at {path}. Preserve any local edits.")
    return data


def materialize_duality():
    rows = [row.split() for row in (HERE / "LocalDuality.lock").read_text().splitlines()]
    if len(rows) != len(NAMES) or {row[3] for row in rows} != NAMES:
        raise ValueError("Unexpected local duality module list")
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for before, _, key, name in rows:
            src = (SOURCE / key).resolve()
            if not src.is_relative_to(SOURCE.resolve()):
                raise ValueError(f"Invalid source path {key}")
            (root / name).write_bytes(checked(src, before))
        subprocess.run(["git", "apply", "--no-index", "--whitespace=error",
                        str(HERE / "LocalDuality.patch")], cwd=root, check=True)
        results = {name: checked(root / name, after) for _, after, _, name in rows}
        for _, after, _, name in rows:
            dst = HERE / "Bridge" / name
            if dst.exists():
                checked(dst, after)
        for name, data in results.items():
            dst = HERE / "Bridge" / name
            if not dst.exists():
                with dst.open("xb") as out:
                    out.write(data)
    print("Verified the four derived local duality modules")


if __name__ == "__main__":
    materialize_duality()
