"""Compare finite calculations from four paper collections with their transcripts."""
from pathlib import Path
import subprocess
import sys

PAPERS = Path(__file__).resolve().parents[1] / "papers"
SCRIPTS = {
    "all-degrees": ["checks"],
    "rank-distribution": ["cubic_checks", "quartic_check", "sign_checks"],
    "cubic-rank": ["check_lines", "image_checks", "local_sign_checks",
                   "mirror_checks", "quartet_checks"],
    "nonabelian/Checks": ["check_balance", "check_class_two", "check_tensor"],
}


def main():
    for collection, names in SCRIPTS.items():
        for name in names:
            directory = PAPERS / collection
            result = subprocess.run([sys.executable, "-B", name + ".py"],
                                    check=True, cwd=directory, stdout=subprocess.PIPE)
            transcript = name
            if collection == "nonabelian/Checks":
                transcript = name.removeprefix("check_") + "_checks"
            if result.stdout != (directory / (transcript + ".txt")).read_bytes():
                raise SystemExit(f"Transcript mismatch for {collection}/{name}.py")
            print(f"Matched {collection}/{transcript}.txt")


if __name__ == "__main__":
    main()
