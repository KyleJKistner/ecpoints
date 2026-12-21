# Quadratic layers and nonabelian extensions

This is a mathematical research draft dated 20 December 2026. The results are proposed deductions for external review. No Lean proof or priority certificate is included.

## Reproduce

- Run 'python3 check_eleven.py' with Python 3 and assertions enabled. It uses only the standard library. Integer and rational comparisons produce the two tables and the quoted lower bounds. Printed floating-point values are for readability.
- Run 'pdflatex -halt-on-error Quadratic_Layers.tex' twice in this directory using a standard TeX Live installation with Latin Modern and the packages listed in preamble.tex.

## Independent checks and dependencies

- Section 1 gives the integral assembly over a quadratic extension of a number field. Check the two local Kummer conditions at 2, the duality step, and how the decomposition treats both divisible parts.
- Section 2 uses Smith II, Theorem 2.14 for each fixed lower field. The passage to varying lower fields uses the convergent series in Klüners. Heights are absolute field discriminants. The statement about unmarked dihedral closures uses the minimum quartic discriminant.
- Section 3 can be reviewed independently of the integral theorem, the normal limit, and Sections 4–7. It uses the S3 case of Smith over seven quadratic bases, the local parity formula, quadratic counting, the modular interpretation and the central-value criterion. The script checks finite arithmetic only. The quoted field counting constants and all external theorems are inputs.
- Sections 4–5 propose the multiquadratic corank law. The main item to scrutinize is the uniform use of the individual grid arguments in Smith II, Section 10.4. The ordinary unweighted theorem alone would not justify this step.
- Section 6 gives obstructions. Section 7 treats the odd Heisenberg group. Its construction proves existence subject to the written argument. It gives no estimate of how often the specified fields occur.
- No claim here relies on the earlier draft's proposed odd-prime density theorem. References are linked where used.
