# Arithmetic identification of the paired Selmer matrix

Research package, 20 December 2026

Read **Arithmetic_Identification.pdf** for the ten-page derivation and **Arithmetic_Reviews.md** for five independent GPT-6.3 reviews and the response to each. These are AI reviews. They give no human certification or claim of priority.

## Main result

Let the first-order twist be 1 − εψ with ψ the replacement marking minus the baseline marking. For the old ring R with square-zero extension D and aligned residual bases, the formal calculation gives an invertible V reducing to the identity, with

    V† M V = ε (Z₁ − Z₀)ᵗ.

The two marked invariants are +1 and −1 in baseline–replacement order. The leading target is annihilated by the old maximal ideal, so the coordinate change has no effect in the application. The same conclusion holds through a chain of compatible comparisons with either orientation.

## Files and entry points

- **paper/Cyclic_Stability.pdf** and the TeX sources give the revised 50-page article. Section 1 now explains basis transport, computes the scalar including its sign and distinguishes auxiliary quotients from the old governing field. Appendices A and B clarify the use of duality and what Lean checks.
- **lean/** contains 68 source modules and the root import, a fresh build script, kernel replay, the transcript and reproduction instructions. The previous 53 source modules are unchanged. The main declarations are Selmer.Arithmetic.construct, Selmer.Identification.identify and Selmer.Transfer.specialize.
- **arithnote/** has the sources for the new note. Run pdflatex twice on Arithmetic_Identification.tex, then python finish.py with PyMuPDF and ReportLab installed. The resulting PDF in the parent folder has headings, page numbers and bookmarks. Compile the main article three times with pdflatex from paper/.
- **local_check.py** evaluates the two marked local products on finite groups, distinguishes the transpose and checks all 625 lifts of the identity over a small ring. **LOCAL_CHECK.txt** contains the output. The earlier finite example for prime sampling and its output are included separately.
- **Verification_Update.pdf**, **Prime_Selection.pdf**, their source folders and earlier review files document previous stages. Their module counts and accounts of unfinished work describe the releases in which they were written.

## Scope

The cochain theorem is conditional. Its assumptions include a global cup primitive, the actual local conditions and Kummer data, residual exactness and nondegeneracy, and compatible scalar traces for the required supports. Separate formal results help establish these assumptions. A complete realization for the arithmetic Galois objects is still required. Transfer assumes compatible comparison arrows. The full Selmer distribution and rank theorems have not been formalized end to end.

Run `python audit.py` using Python 3.10 or later to check the manifest, transcript and both finite examples. Run the commands in **lean/README.md** for proof checking.
