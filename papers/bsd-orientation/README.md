# Leading terms after the rank conjecture

This archive contains the LaTeX sources for BSD_Orientation.pdf and four independent, reproducible finite checks. The manuscript is a research draft. The absolute complex leading coefficient remains unresolved.

## Build

Run the following from the directory containing exploration using a standard TeX Live installation with Latin Modern, amsmath, microtype, fancyhdr, titlesec, enumitem and hyperref.

    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=exploration exploration/BSD_Orientation.tex
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=exploration exploration/BSD_Orientation.tex
    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=exploration exploration/BSD_Orientation.tex

## Reproduce the checks

Python 3.9 or newer suffices. All four programs use the standard library and local modules. They require no tables or network access.

    python3 exploration/check3/verify563.py
    python3 exploration/check3/heights.py
    python3 exploration/check3/towers.py
    python3 exploration/check3/law.py

The first program checks exact Manin relations, eigenvalue constraints, signs, interval estimates, the auxiliary twist, the tame pairing at 7 and 37, and the four cubic orbit norms.

The second computes the arithmetic matrices over small finite fields using division polynomials. It checks all four directions at each of the three pairs of conductors.

The third uses the modular symbols from the first program. It computes orbit norms by exact determinants for each pair at the stated depth, including all 52 orbits at depth three. The normalized relative valuations should be 8, 32 and 104. It does not use the height calculation.

The fourth compares the probability formula with exhaustive counts at dimensions up to three. It also checks integrality and nonnegativity of counts for further cases.

For a reference run see CHECKS.txt. These computations check finite data and consequences. They do not prove the Selmer comparisons or the general theorems. The claimed group structures use the mathematical arguments in Sections 4 and 5, in addition to the finite checks. The applications of recent preprints are isolated in the manuscript.
