# Prescribed ranks over fields of prime degree

Research draft, 20 December 2026. See Primitive_BSD.pdf and Referee_notes.md.

## Reading order

- Section 1 states the main theorem and distinguishes absolute from relative conclusions.
- Sections 2 through 5 prove the proposed prime-degree result. Section 6 gives discriminant counts in a specified family.
- Section 7 treats arbitrary starting rank and explains the consequence for trace kernels over the rational field.
- Section 8 on pages 26 and 27 is a self-contained numerical example apart from the cited theorems and the descent argument in Section 4.
- Sections 9 and 10 treat the curve of conductor 37 and its twist, including the degree-101 examples.

The statements labeled as theorems are research claims under review. No external referee assessment or machine verification of the proof is implied.

## Rebuild

From the directory containing the positive folder, use a standard TeX Live installation with pdfLaTeX, Latin Modern, titlesec, enumitem and microtype.

```sh
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=positive positive/Primitive_BSD.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=positive positive/Primitive_BSD.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=positive positive/Primitive_BSD.tex
```

## Checks

All Python scripts use the Python 3 standard library. The optional second trace calculation requires a C++ compiler. Run these commands from the directory containing positive.

```sh
python3 positive/verify_example.py
python3 positive/seed.py
python3 positive/finite_checks.py
g++ -std=c++17 -O3 positive/point_count.cpp -o positive/countpoints
positive/countpoints 157 1811 2003021 12022013
```

The four C++ output traces should be −7, 12, 647 and 1634 in that order. The C++ program expects odd prime inputs in its stated numerical range. The Python script checks the primes.

The exact local counts certify the numerical inputs of Section 8. The modular symbol script checks the tables and sample recurrences of Section 9. The additional checks test finite instances of the parity, circuit and determinant calculations. General arguments and the application of cited theorems require mathematical review.

