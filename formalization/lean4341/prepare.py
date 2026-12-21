"""Materialize the Selmer port and the OpenAI sources in OAI.lock. Requires Python 3 and Git."""
import argparse
import hashlib
from pathlib import Path, PurePosixPath
import re
import subprocess
import tempfile

from port import materialize
from audits import materialize_audits
from local_duality import materialize_duality

HERE = Path(__file__).resolve().parent
PIN = "25d68c071b4859f800ddbe07a3d51f37830104d2"
REPO = "https://github.com/openai/math.git"


def lock(name="OAI.lock"):
    entries = {}
    for line in (HERE/name).read_text().splitlines():
        oid, sha, key = line.split(maxsplit=2)
        if not re.fullmatch("[a-f0-9]{40}", oid) or not re.fullmatch("[a-f0-9]{64}", sha):
            raise ValueError("Invalid hash")
        path = PurePosixPath(key)
        if (not key.startswith("OAI/") or path.suffix != ".lean" or ".." in path.parts
                or key != str(path) or "\\" in key or key in entries):
            raise ValueError(key)
        entries[key] = (oid, sha)
    if not entries:
        raise ValueError(f"Empty {name}")
    return entries


def verify(p, entry):
    data = p.read_bytes()
    if hashlib.sha256(data).hexdigest() != entry[1]:
        raise ValueError(f"Hash mismatch at {p}")
    return data


def fetch(root, missing):
    def git(*args, data=None, capture=False):
        return subprocess.run(["git", *args], cwd=root, input=data, check=True,
                              stdout=subprocess.PIPE if capture else None).stdout

    git("init", "--quiet")
    git("remote", "add", "origin", REPO)
    git("fetch", "-q", "--no-tags", "--depth=1", "--filter=blob:none", "origin", PIN)
    tree = git("ls-tree", "-rz", PIN, "lean/OAI", capture=True)
    objects = {}
    for row in tree.split(b"\0"):
        if row:
            meta, path = row.decode().split("\t", 1)
            if meta.startswith("100644 blob "):
                objects[path] = meta.split()[2]
    paths = []
    for key, (oid, _) in missing.items():
        if objects.get("lean/"+key) != oid:
            raise ValueError(f"Path does not match OpenAI commit {PIN} at {key}")
        paths.append("lean/"+key)
    oids = sorted({entry[0] for entry in missing.values()})
    git("-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q", "--no-tags",
        "--no-write-fetch-head", "--recurse-submodules=no", "--filter=blob:none",
        "--no-auto-maintenance", "--stdin", "origin", data=("\n".join(oids)+"\n").encode())
    git("--literal-pathspecs", "checkout", PIN, "--pathspec-from-file=-",
        "--pathspec-file-nul", data=("\0".join(paths)+"\0").encode())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--local", type=Path, help="Path to a checkout of openai/math")
    parser.add_argument("--sha", action="store_true", help="Also prepare SAV.cor10 and Sha finiteness")
    args = parser.parse_args()
    materialize()
    materialize_audits()
    out = HERE/"upstream"
    entries = lock()
    if args.sha:
        extra = lock("ShaAV.lock")
        if set(entries).intersection(extra):
            raise ValueError("ShaAV.lock overlaps OAI.lock")
        entries.update(extra)
    missing = {}
    for key, entry in entries.items():
        p = out/key
        if p.exists():
            verify(p, entry)
        else:
            missing[key] = entry
    if missing:
        with tempfile.TemporaryDirectory() as tmp:
            root = args.local or Path(tmp)
            if args.local is None:
                fetch(root, missing)
            for key, entry in missing.items():
                data = verify(root/"lean"/key, entry)
                p = out/key
                p.parent.mkdir(parents=True, exist_ok=True)
                with p.open("xb") as dst:
                    dst.write(data)
    materialize_duality()
    print(f"Verified {len(entries)} files from openai/math at {PIN}")


if __name__ == "__main__":
    main()
