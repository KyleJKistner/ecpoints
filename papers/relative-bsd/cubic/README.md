# Relative BSD research archive

Start with cubic/Research_Review.md and cubic/Relative_BSD.pdf, particularly §§17–18. The PDF contains proposed proofs for independent review. No human or formal verification is implied.

## Documents

| File | Scope |
|---|---|
| Relative_BSD.pdf | Principal manuscript on rank and relative leading coefficients, prescribed primary groups, discriminant estimates, and a worked biquadratic example |
| Affine_BSD.pdf | Separate nonabelian base-change construction for rational quadratic twists with hypotheses on finiteness made explicit |
| Artin_Rank.pdf | Separate study of tower statistics. Some analytic assertions use a preprint with an unresolved period comparison. The draft distinguishes Selmer coranks, actual ranks, and analytic orders. |
| Cubic_BSD.pdf | Exploratory attempt at all cyclic cubics. The central geometric comparison remains unverified. Theorem 8.1 is conditional. |
| Dirichlet_Twists.pdf | Alternative criteria and a proposed period comparison with an unresolved interpolation step |

The four companion documents record other attempts. No implication in the principal manuscript depends on their open steps.

## Reproduce the checks

Run from the directory containing the cubic folder. A standard Python 3.9 or later installation suffices for the Python calculations. Keep assertions enabled.

    python3 cubic/check_seed.py
    python3 cubic/check_twists.py
    g++ -std=c++17 -O3 -fopenmp cubic/mass.cpp -o mass
    ./mass | python3 cubic/verify_mass.py

Compare with cubic/check_seed.txt, cubic/check_twists.txt and cubic/mass_check.txt. The first script checks rational and finite-field identities for the example and computes the exact modular-symbol sum. The second checks a finite sample of twist valuations under the specified normalization and residual assumptions. The final pair implements bounds on the example in Artin_Rank.pdf. The elliptic-curve proofs extend well beyond these calculations.

## Rebuild the documents

Use a standard TeX Live installation with pdfLaTeX, Latin Modern, microtype, enumitem, fancyhdr, titlesec and the AMS packages. Run the following command three times from the directory containing cubic, replacing Relative_BSD with each other document name if desired.

    pdflatex -interaction=nonstopmode -halt-on-error -output-directory=cubic cubic/Relative_BSD.tex

SHA256SUMS lists the archived file hashes. PDF bytes may differ after rebuilding because of metadata and local TeX versions.
