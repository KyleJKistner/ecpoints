"""Repeat the nine finite calculations from the three paper collections."""
from pathlib import Path
import subprocess
import sys

PAPERS = Path(__file__).resolve().parents[1] / "papers"
SCRIPTS = {
    "all-degrees": ["checks"],
    "rank-distribution": ["cubic_checks", "quartic_check", "sign_checks"],
    "cubic-rank": ["check_lines", "image_checks", "local_sign_checks",
                   "mirror_checks", "quartet_checks"],
}


def main():
    for collection, names in SCRIPTS.items():
        for name in names:
            directory = PAPERS / collection
            result = subprocess.run([sys.executable, "-B", name + ".py"],
                                    check=True, cwd=directory, stdout=subprocess.PIPE)
            if result.stdout != (directory / (name + ".txt")).read_bytes():
                raise SystemExit(f"Transcript mismatch for {collection}/{name}.py")
            print(f"Matched {collection}/{name}.txt")


if __name__ == "__main__":
    main()
