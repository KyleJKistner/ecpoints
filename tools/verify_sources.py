"""Check the restored originals, expanded sources and Selmer Git tree offline."""
import csv
import hashlib
from pathlib import Path
import subprocess
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
BUNDLE_HEAD = "85dfba1c9f662a4c62f2548737a81678d5f55d66"
BUNDLE_TREE = "6b6ae551aadfcc9bfe44a87c30a24c11d0a5751a"


def require(condition, label):
    if not condition:
        raise ValueError(label)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def check_zip(archive, expanded, prefix):
    count = 0
    with ZipFile(archive) as z:
        require(z.testzip() is None, archive.name)
        if not expanded:
            return 0
        target = (ROOT / expanded).resolve()
        require(target.is_relative_to(ROOT), expanded)
        for info in z.infolist():
            if info.is_dir():
                continue
            name = info.filename
            require(name.startswith(prefix), name)
            path = (target / name.removeprefix(prefix)).resolve()
            require(path.is_relative_to(target), name)
            require(path.read_bytes() == z.read(info), name)
            count += 1
        require(count > 0, archive.name)
    return count


def check_bundle(path):
    # Work in a disposable bare repo. No checkout, network or branch changes.
    with tempfile.TemporaryDirectory() as tmp:
        def git(*args):
            return subprocess.check_output(
                ["git", "-C", tmp, *args], stderr=subprocess.STDOUT
            ).decode().strip()

        git("init", "--bare", "-q")
        git("bundle", "verify", str(path))
        git("bundle", "unbundle", str(path))
        git("fsck", "--full", "--no-dangling", BUNDLE_HEAD)
        tree = git("rev-parse", BUNDLE_HEAD + ":formalization/selmer")
        require(tree == BUNDLE_TREE, "Wrong bundle subtree")
        for line in git("ls-tree", "-r", tree).splitlines():
            entry, name = line.split("\t", 1)
            mode, kind, expected = entry.split()
            base = ROOT / "formalization" / "selmer"
            file = (base / name).resolve()
            require(file.is_relative_to(base) and kind == "blob", name)
            require(git("hash-object", "--no-filters", str(file)) == expected, name)
            require(mode == ("100755" if name == "lean/check.sh" else "100644"), name)


def main():
    with (ROOT / "catalog.csv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    names = {r["original_name"] for r in rows}
    require(len(names) == len(rows), "Duplicate catalog entry")
    originals = members = 0
    for row in rows:
        if not row["original_path"]:
            continue
        path = (ROOT / row["original_path"]).resolve()
        require(path.is_relative_to(ROOT / "originals"), path)
        require(path.name == row["original_name"], path)
        require(path.stat().st_size == int(row["original_bytes"]), path)
        require(digest(path) == row["sha256"], path)
        if path.suffix == ".zip":
            members += check_zip(path, row["expanded_path"], row["archive_prefix"])
        if path.name == "Selmer_Lean.bundle":
            check_bundle(path)
        originals += 1
    require(originals > 0, "No original files found")
    print(f"Verified {originals} original files and {members} expanded files.")


if __name__ == "__main__":
    main()
