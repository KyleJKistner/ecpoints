"""Check the restored originals, expanded sources and Selmer Git tree offline."""
import argparse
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


def check_video(path, row, save):
    name = row["original_name"]
    require(name == "Three_New_Points.mp4" and path.name == name + ".parts", path)
    parts = [path / f"part{i:02}" for i in range(1, 4)]
    require(sorted(path.glob("part*")) == parts, "Expected exactly three video parts")
    require(all(p.is_file() and not p.is_symlink() for p in parts), path)
    data = b"".join(p.read_bytes() for p in parts)
    require(len(data) == int(row["original_bytes"]), "Video size mismatch")
    require(hashlib.sha256(data).hexdigest() == row["sha256"], "Video checksum mismatch")
    if save:
        target = ROOT / name
        if target.exists():
            require(not target.is_symlink() and digest(target) == row["sha256"],
                    f"Won't replace an existing file at {target}")
        else:
            with target.open("xb") as stream:
                stream.write(data)
        print(f"Verified video at {target}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--video", action="store_true",
                        help="Also assemble Three_New_Points.mp4 at the repository root")
    args = parser.parse_args()
    with (ROOT / "catalog.csv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    names = {r["original_name"] for r in rows}
    require(len(names) == len(rows) == 78, "Expected 78 distinct catalog entries")
    originals = members = 0
    for row in rows:
        require(row["original_path"], row["original_name"])
        path = (ROOT / row["original_path"]).resolve()
        require(path.is_relative_to(ROOT / "originals"), path)
        if row["coverage"] == "original_in_parts":
            check_video(path, row, args.video)
        else:
            require(path.name == row["original_name"], path)
            require(path.stat().st_size == int(row["original_bytes"]), path)
            require(digest(path) == row["sha256"], path)
        if path.suffix == ".zip":
            members += check_zip(path, row["expanded_path"], row["archive_prefix"])
        if path.name == "Selmer_Lean.bundle":
            check_bundle(path)
        originals += 1
    require(members == 878, "Expected the full set of 878 expanded files")
    print(f"Verified {originals} original files and {members} expanded files.")


if __name__ == "__main__":
    main()
