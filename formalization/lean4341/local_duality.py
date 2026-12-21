"""Build the two-prime adaptation from the four locked OpenAI sources."""
import hashlib
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "upstream/OAI/NumberTheory/Transcendence"
NAMES = {"TwoKummer.lean", "TwoCup.lean", "TwoUpper.lean", "TwoDual.lean"}

# Earlier generated output on lean4341/bridge at 612d5b0 and 891ab26.
PREVIOUS = {
    "TwoCup.lean": "4c3d4818c31d28ef807a16893d321ba1077894cea760c223393dbad4b0374f4e",
    "TwoUpper.lean": "1ea82861681095663eff581d3b59cd220ced7763e4b1ba5a8f776417d5cd7240",
}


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
        pending = {}
        for _, after, _, name in rows:
            dst = HERE / "Bridge" / name
            if dst.is_symlink():
                raise ValueError(f"Unexpected symbolic link at {dst}")
            if not dst.exists():
                pending[name] = None
            elif hashlib.sha256(dst.read_bytes()).hexdigest() != after:
                prior = PREVIOUS.get(name)
                checked(dst, prior)
                pending[name] = prior
        for name, prior in pending.items():
            dst = HERE / "Bridge" / name
            if prior is None:
                with dst.open("xb") as out:
                    out.write(results[name])
            else:
                with tempfile.TemporaryDirectory(dir=dst.parent) as stage:
                    new = Path(stage) / name
                    new.write_bytes(results[name])
                    checked(dst, prior)
                    new.replace(dst)
        for _, after, _, name in rows:
            checked(HERE / "Bridge" / name, after)
    print("Verified the four derived local duality modules")


if __name__ == "__main__":
    materialize_duality()
