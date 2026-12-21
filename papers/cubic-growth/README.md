# Rank growth across cubic fields

Research draft of 20 December 2026. Read the first page for a summary and the last page for references. No claim of publication priority is made.

## What depends on what

* Sections 1 and 2 count fields with odd growth. This gives a lower bound for positive growth because a gain of two is possible.
* Sections 3 through 5 give the proposed arithmetic transfer from a quadratic twist to a cubic field and a worked example. The main steps to scrutinize are local descent, the conductor bound and the use of twist averages with extra local conditions.
* Sections 6 and 7 give separate arguments for special curves or fields. These and the preceding sections do not require the earlier common matrix construction.
* Section 8 extends the earlier matrix strategy on paper. It depends on unresolved verification of that strategy. The two earlier research drafts are in the reference folder.
* Where the draft invokes [O], an external preprint and its announced formalization supply the equality between Selmer corank and rank over number fields. That work has not been independently replayed here. The distinction between a finite Selmer dimension and a corank is explained in Section 1.

## Reproduce the checks

Run the commands from this directory. The PDF uses a standard TeX Live installation with the packages named in preamble.tex.

```sh
pdflatex -halt-on-error Cubic_Growth.tex
pdflatex -halt-on-error Cubic_Growth.tex
python3 check.py
```

The Python checks use the standard library on Python 3.10 or later. Compare the output with CHECKS.txt. They verify finite calculations only.

For the Lean check, use a built Mathlib v4.19.0 checkout, including its dependencies, and the Lean 4.19.0 binary. Adjust the two paths to the installation.

```sh
ML_ROOT=/path/to/mathlib LEAN=/path/to/bin/lean bash check_lean.sh
```

The recorded output is in lean_replay.txt. Transfer.lean proves the fixed-space injection and dimension inequality under the linear algebra assumptions. The identification with arithmetic Selmer groups and the estimates counting fields are paper arguments. This small Lean check is independent of the external formalization in [O].
