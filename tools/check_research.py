"""Run the research calculations with the Python standard library and Git."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def main():
    if not __debug__:
        raise SystemExit("Run without -O and unset PYTHONOPTIMIZE to enable assertions.")
    python = [sys.executable, "-B"]
    subprocess.run(python + ["tools/verify_sources.py"], cwd=ROOT, check=True)
    subprocess.run(python + ["-m", "unittest", "discover", "-s", "checks"],
                   cwd=ROOT, check=True)

    scripts = sorted((ROOT / "checks" / "selmer").glob("*.py"))
    if not scripts:
        raise SystemExit("Missing Selmer calculations")
    for path in scripts:
        result = subprocess.run(python + [str(path)], cwd=ROOT, check=True,
                                stdout=subprocess.PIPE)
        record = path.with_suffix(".txt")
        if record.is_file() and result.stdout.replace(b"\r\n", b"\n") != (
                record.read_bytes().replace(b"\r\n", b"\n")):
            raise SystemExit(f"Transcript mismatch for {path.name}")
        print(f"Passed {path.relative_to(ROOT)}", flush=True)


if __name__ == "__main__":
    main()
