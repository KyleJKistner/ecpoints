Three questions after rank BSD
Research draft dated 19 December 2026

To build the manuscript using TeX Live with pdfLaTeX, run twice
    pdflatex -halt-on-error Twists_and_BSD.tex
    pdflatex -halt-on-error Twists_and_BSD.tex

To check the finite calculations, use Python 3.9 or later without
optimization. No third-party modules are needed.
    python3 check_twists.py
    python3 check_family.py

verification.txt contains a reference run of both checkers. The first
checker tests the two rational sections and both possible 22-column
matrices for the fixed curve, including a common nonsingular minor and
the class of the third point. The second tests the 48 possible matrices
and section identities for the varying family. It uses exact arithmetic.
The scripts do not verify the cited papers, the infinite-family proofs,
or the analytic arguments. They do not compute the coordinates of the
third rational point.

The source files follow the order of the manuscript.
    Twists_and_BSD.tex   Overview, conventions and file order
    twists.tex           Fixed-curve rank three and third-point class
    family.tex           Infinitely many distinct j-invariants
    split.tex            Rank two for split cubics and Selmer minimality
    nonsplit.tex         Partial rational two-torsion and a reduction
                         to open prime-value conjectures
    conductor.tex        Mean rank in conductor order
    product.tex          Sharp Euler products and sampled fluctuations

The results are proposed proofs and reductions. The summary page and
individual theorem statements specify the hypotheses. Rank BSD, elliptic
RH, the truncated Vojta inequality and the cited prime and counting
theorems are external inputs as indicated in the text.
