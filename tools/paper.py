"""List, search or print page ranges from the project's text extractions."""

import argparse
import csv
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MARKER = re.compile(r"^―― Page (\d+) of (\d+) ――$", flags=re.MULTILINE)


def read_pages(row):
    raw = (ROOT / row["repository_path"]).read_text(encoding="utf-8")
    markers = list(MARKER.finditer(raw))
    total = int(row["pages"])
    if len(markers) != total or any(
        m.groups() != (str(n), str(total)) for n, m in enumerate(markers, 1)
    ):
        raise ValueError(f'Check the page sequence in {row["repository_path"]}')
    offsets = [m.start() for m in markers] + [len(raw)]
    return [raw[a:b].rstrip() for a, b in zip(offsets, offsets[1:])]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--list", action="store_true", help="list paper names and lengths")
    mode.add_argument("--find", metavar="TEXT", help="locate a phrase across papers")
    parser.add_argument("paper", nargs="?", help="paper name from --list")
    parser.add_argument("pages", nargs="?", help="page number or inclusive range, e.g. 4-6")
    args = parser.parse_args()
    with (ROOT / "catalog.csv").open(encoding="utf-8", newline="") as f:
        papers = {
            Path(r["original_name"]).stem: r
            for r in csv.DictReader(f) if r["coverage"] == "extracted_text"
        }
    if args.list or args.find is not None:
        if args.paper:
            parser.error("use a paper name separately from --list and --find")
        if args.list:
            for name, row in papers.items():
                print(f"{name}\t{row['pages']} pages\t{row['repository_path']}")
            return
        phrase = " ".join(args.find.casefold().split())
        if not phrase:
            parser.error("provide a nonempty phrase")
        for name, row in papers.items():
            hits = [
                str(n) for n, page in enumerate(read_pages(row), 1)
                if phrase in " ".join(page.casefold().split())
            ]
            if hits:
                print(f"{name}\t{', '.join(hits)}")
        return
    if args.paper not in papers:
        parser.error("choose a name from --list")
    pages = read_pages(papers[args.paper])
    spec = args.pages or f"1-{len(pages)}"
    if not re.fullmatch(r"[0-9]+(-[0-9]+)?", spec):
        parser.error("use a page number or range, e.g. 4-6")
    first, _, last = spec.partition("-")
    start, end = int(first), int(last or first)
    if not 1 <= start <= end <= len(pages):
        parser.error(f"choose pages between 1 and {len(pages)} in ascending order")
    print("\n\n".join(pages[start - 1:end]))


if __name__ == "__main__":
    main()
