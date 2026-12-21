# Three cubic directions distinguish Tate–Shafarevich groups of the same order

**Proposed extension of BSD Orientation §§4–5 and 8.** This is a mathematical derivation and a reproducible finite calculation. It depends on the Selmer presentation and tangent identification in those sections. The explicit triples use the comparison with tame heights in [Proposition 2.6](../../text/bsd/BSD_Orientation.txt#L922-L1046). The density uses [Theorem 4.1](../../text/bsd/BSD_Orientation.txt#L1237-L1418) at three. Generic matrix calculations and the explicit curve arithmetic are checked in [test_three.py](../../checks/test_three.py). None of these computations proves the cited cohomological identifications.

## 1. Two concrete predictions

Consider
$$
 E:y^2+xy+y=x^3+x^2-10x+6,\qquad N=18097,\quad p=3.
$$
The curve is the ordinary rank-three example in [Kim, Appendix A.1](https://arxiv.org/pdf/2505.09121#page=35), where its base Selmer group is computed by another method. Let $F(\ell_1,\ell_2,\ell_3)$ be the compositum of the unique cyclic cubic fields in $\mathbf Q(\mu_{\ell_i})$. Put $B_L=\mathrm{Sha}(E/L)[3^\infty]$, $C_s=\mathbf Z/s\mathbf Z$.

Subject to the indicated inputs, for both triples below every cubic subfield has $B_L=0$, every degree-nine subfield has $B_L=C_3^6$, the rank is three everywhere and the point group is $E(\mathbf Q)$ everywhere. Both full fields have $\#B_F=3^{30}$. But the groups are different.

| $(\ell_1,\ell_2,\ell_3)$ | Possibilities for $B_F$ | Minimum number of generators |
|---|---|---|
| $(61,139,337)$ | $C_9^{12}\oplus C_3^6$ | 18 |
| $(73,109,223)$ | $C_9^6\oplus C_3^{18}$ or $C_9^8\oplus C_3^{14}$ | 24 or 22 |

This also gives a positive-density phenomenon with a finite exact proportion in independent boxes. For $p=3$, initial rank three, zero $B_{\mathbf Q}$, and hypotheses (L1)–(L3), choose three distinct primes with $\ell\equiv1\bmod3$, $\ell\nmid3N$, and $3\nmid\#E(\mathbf F_\ell)$. The condition that **every** nonzero linear combination of their three residual tangent matrices is invertible has relative box density
$$
  \frac{13312}{1594323}.
$$
Conditional on this event each of the two **rows** of the table has probability $1/2$, with the second row treated as one event. There is no claimed split between its two possible groups. The proof below uses a small exhaustive count. The existence of two separate positive-density cases also follows without enumeration, by specifying one normalized triple of matrices of each type.

Related comparisons include [Bartel, equation (2.5) and §4](https://arxiv.org/pdf/1204.1166#page=4) for the Brauer-relation approach, [Shaibat, Theorems 1 and 3](https://hexagonmath.org/pdf/2612.03059v1#page=2) in one direction at $p\ge5$, and the [draft's own §8.1](../../text/bsd/BSD_Orientation.txt#L1969-L1996) for the order in arbitrary abelian $p$-groups. No priority is claimed.

**Comparison with the earlier project draft.** [Selmer Law, Theorem 7.1](../../text/selmer/Selmer_Law.txt#L1105-L1120) already predicts all three groups and the same fraction $13312/1594323$ in its restricted family of marked fields ordered by conductor. It uses [this very curve](../../text/selmer/Selmer_Law.txt#L1244-L1264). Its proposed conditional probabilities for 24, 22 and 18 generators are $1/54,13/27,1/2$. Grouping the first two gives $1/2$. Here the sampling is by independent prime boxes. The contribution under review is a direct route via tame heights to the two **specified** triples, with the second triple unresolved at second order. The agreement in the fractions alone does not transfer a law from one family to the other. Compare the [finite matrix check](../../checks/selmer/cubic_directions.py) with the [calculation for the specified primes](../../checks/test_three.py).

## 2. The arithmetic reduction

Use the minimal paired differential $M$ over $\mathbf Z_3[G]$, $G=C_3^3$, from [§§4.3–5.1](../../text/bsd/BSD_Orientation.txt#L1430-L1644). The same mapping-fiber argument applies to any fixed number of silent primes. Its cokernel $X_F$ is the dual $3^\infty$-Selmer group, and every quotient specializes to the analogous presentation downstairs. Since $X_{\mathbf Q}=\mathbf Z_3^3$, the matrix has size three and its augmentation is the zero matrix. Writing $X,Y,Z$ for the three generators minus 1, its residual linear part is
$$
  A X+B Y+C Z
$$
in a common paired basis, with $A,B,C$ symmetric over $\mathbf F_3$. Assume
$$
 \det(aA+bB+cC)\ne0
 \quad\text{for all }(a,b,c)\in\mathbf F_3^3\setminus\{0\}.
 \tag{*}
$$
Every nontrivial character has values in the cube roots of unity. At $\pi=\zeta_3-1$, the matrix divided by $\pi$ reduces to the associated invertible linear combination. Thus its determinant has $\pi$-valuation three. Only the trivial character contributes free rank, which stays three. The old rank-three points imply Mordell–Weil rank three and finiteness of $B_F$, and likewise in all subfields.

In fact the point groups are unchanged. At each ramified prime $\ell$ of good reduction the local ramification index is odd and divides $\ell-1$, hence is strictly smaller than $\ell-1$. The formal logarithm is injective on the entire maximal ideal, so reduction is injective on torsion. For any point $P$ the difference $\sigma P-P$ is torsion by rank stability and reduces to zero for $\sigma$ in inertia. It therefore vanishes. The inertia groups generate $G$, by the three distinct prime conductors. This argument also proves point equality in the one- and two-direction results, and in any rank-stable tamely ramified odd abelian field unramified at the bad primes.

To compute the order, let $I$ be the augmentation ideal. On $I^3$ the matrix acts injectively with finite cokernel of order $3^{39}$, since the 26 nontrivial characters each contribute valuation $3/2$. The augmentation snake lemma gives an exact sequence
$$
 0\longrightarrow(\mathbf Z/27)^3\longrightarrow
 \mathrm{coker}(M|_{I^3})\longrightarrow X_F
 \longrightarrow X_{\mathbf Q}\longrightarrow0.
$$
The first term follows because the kernel of $M$ over the rationals is precisely the invariant part, and the integral invariant vectors are norm multiples. It follows that $\#B_F=3^{39-9}=3^{30}$. This reasoning is algebraic, with no use of a complex leading-term comparison.

Restriction of (*) to any one- or two-dimensional subspace gives the asserted proper-subfield groups by [Theorems 4.5 and 5.1](../../text/bsd/BSD_Orientation.txt#L1430-L1539). In particular each norm $N_J$ for $|J|=3$ has image on $B_F$ killed by three, since it factors through $B_{F^J}$. There are 13 such subgroups and
$$
 \sum_{|J|=3} N_J=N_G+12.
$$
The full norm kills $B_F$, so $36B_F=0$, hence $9B_F=0$. Now only the number of generators remains to be determined.

## 3. A residual calculation independent of cubic and higher terms

Take an arbitrary lift of $M\bmod3$ to $\mathbf F_3[[X,Y,Z]]$, and set $D=\mathbf F_3[[Y,Z]]$. The cokernel before the three cubic relations is free of rank three over $D$. Indeed, reducing modulo $(Y,Z)$ gives $X$ times an invertible matrix, hence an injective map with cokernel $\mathbf F_3^3$. Weierstrass preparation on the determinant gives finiteness over $D$, and vanishing of $\mathrm{Tor}_1^D(-,\mathbf F_3)$ gives freeness. Use the images of the target basis. The action of $X$ is a matrix $T$ satisfying
$$
 T=-(U Y+V Z)+O((Y,Z)^2),\qquad U=BA^{-1},\quad V=CA^{-1}.
$$
This order of multiplication follows by writing the column relations $TA+BY+CZ=0$ to first order.

In $D_0=\mathbf F_3[Y,Z]/(Y^3,Z^3)$, impose $X^3=0$ by taking the cokernel of $T^3$ on $D_0^3$, of dimension 27 over $\mathbf F_3$. Define
$$
 H(U,V)=U^2V+UVU+VU^2 .
$$
Then
$$
 T^3=-Y^2 Z H(U,V)-Y Z^2 H(V,U)+Y^2Z^2 W
 \tag{1}
$$
for a matrix $W$ over $\mathbf F_3$. Only the quadratic part of $T$ beyond its linear term can affect $W$. This explicitly exhibits the obstruction to extending the two-direction formula by assuming that all generic triples have the same elementary divisors. The Frobenius map does not distribute over these matrix sums.

* If $H(U,V)$ is invertible, constants map injectively into degree three modulo degree four. Multiples of $Z$ already fill degree four. Higher degrees map to zero. Therefore $T^3$ has rank exactly six, even with the unknown $W$. Hence $\dim X_F/3=21$, giving 18 generators of $B_F$.
* If $U,V$ commute, both cubic coefficients vanish, so $T^3$ has rank at most three. Then $\dim X_F/3\ge24$. The number of generators of $B_F$ is $24-\mathrm{rank}(W)$ and is even by Cassels–Tate duality. It is therefore 22 or 24.

If $u$ and $v$ count factors of order 9 and 3, respectively, then $2u+v=30$ and $u+v$ equals this generator count. This proves the structures in §1. The test is insensitive to scaling any of the three markings by a unit, and to changing the common Selmer basis by congruence, which conjugates $U,V$.

## 4. Finite matrix counts

Without any enumeration, the following two choices work with $A=I_3$.
$$
 B=\begin{pmatrix}0&0&1\\0&1&1\\1&1&0\end{pmatrix},\qquad
 C_1=\begin{pmatrix}0&1&0\\1&2&2\\0&2&2\end{pmatrix},\qquad C_2=B^2 .
$$
Both pass all 13 determinant tests. For $C_1$ the first mixed coefficient is invertible and $C_2$ commutes with $B$. Thus the uniform law on marked tangents in Theorem 4.1 alone gives positive density in both cases.

For the precise count there are 729 symmetric matrices of size three, of which 468 are invertible. Any such first matrix is congruent to the identity up to a nonzero scalar, by classification over odd finite fields in odd dimension. One may also diagonalize directly over $\mathbf F_3$, changing the common scalar so that the determinant is 1, and use the two orthogonal vectors $(1,1),(1,-1)$ of norm 2 to change a remaining $(2,2)$-block to $(1,1)$. Normalize $A=I_3$. For each of $B,C$ individually the three constraints against $A$ leave 192 possibilities. Testing the $192^2$ ordered pairs against all 13 directions leaves exactly 3456 with $BC=CB$, and 3456 others. In all of the latter $H(B,C)$ is invertible. These counts are reproduced by **test_exhaustive_ternary**. Thus each row of §1 has probability $468\cdot3456/729^3=6656/1594323$. Independent cutoffs on the primes give the product law by the fixed-prime distribution, and excluding coincidences costs density zero. Scaling invariance removes the markings. The proportions hold for this method's event, without asserting they count all fields exhibiting either abstract group.


## 5. Base curve and an independent analytic certificate

The minimal model has $b_2=5,\ b_4=-19,\ b_6=25,\ c_6=-8945,\ \Delta=18097$, a prime. It is nonsplit multiplicative there, with local component order 1. The group of nonsingular points has order 18098, prime to three. The sign is $-1$. At 2 and 3 the traces are both $-1$, so 3 is ordinary and non-anomalous. Inertia at 18097 gives a full unipotent on $T_3E$ by Tate uniformization, and irreducibility at 2 gives a conjugate with a different fixed line modulo 3. Together they generate the special linear subgroup and the determinant is full. Thus the residual, ordinary, and bad-local conditions hold.

In fact the only possible rational prime isogeny degrees by [Mazur, Theorem 4](https://www.math.columbia.edu/~goldfeld/Mazur-Goldfeld1978.pdf#page=3) are 2, 3, 5 and 7. In these four characteristics the Frobenius polynomials at $3,2,2,3$, respectively, are irreducible. Hence $E$ is the optimal curve and its Manin constant has absolute value 1 by [Česnavičius, Theorem 2.11](https://arxiv.org/pdf/1703.02951). Consider the points
$$
 P=(-4,2),\qquad Q=(-1,4),\qquad R=(0,2).
$$
The following reductions detect their independence modulo three. In each row multiply by the displayed order divided by three.

| Prime | Order | $P$ | $Q$ | $R$ |
|---|---:|---|---|---|
| 19 | 24 | $(13,5)$ | $(13,0)$ | $(13,0)$ |
| 41 | 51 | 0 | 0 | $(31,19)$ |
| 43 | 42 | 0 | $(22,38)$ | $(22,25)$ |

Here is a way to get the required upper bound and the µ input for the optional analytic conclusions independently of Kim's numerical table. Write $F(z)=\sum_{n\ge1}(a_n/n)e^{2\pi i n z}$ and $I(a/d)=F(a/d)$ for the boundary modular integral. For $d=27$, $b\equiv-(aN)^{-1}\bmod d$, the Fricke relation and a matrix $\left(\begin{smallmatrix}a'&a\\Nb&d\end{smallmatrix}\right)$ of determinant one give
$$
 I(a/d)=F((a+i/\sqrt N)/d)-F((b+i/\sqrt N)/d).
$$
The minus sign is the global root number. Let $\omega_0$ be the primitive positive real period. Since $I(0)=0$ and $a/d$ is equivalent to the cusp zero, $I(a/d)$ is a period. Its real part is an integer multiple of $\omega_0$, since the discriminant is positive and the lattice rectangular. The total real period is $2\omega_0$. If $e_1$ is the largest real root of $4x^3+5x^2-38x+25$, then $e_1<3$ and
$$
 \omega_0=2\int_{e_1}^\infty\frac{dx}{\sqrt{4x^3+5x^2-38x+25}}
   >\frac4{\sqrt{17}}.
$$
For the lower bound restrict to $x\ge3$ and use $4x^3+5x^2-38x+25\le(17/3)x^3$.

For $a=4^i\bmod27$, $0\le i<9$, the rational-interval calculation bounds $\Re I(a/27)$ to within $0.001$ of $1.854$ times the respective entry of
$$
  (-1,1,-1,-1,1,0,-1,1,1).
$$
Therefore the listed integers are the exact normalized values $\Re I(a/27)/\omega_0$. For reproducibility the script counts the reductions to determine prime coefficients, uses the Hecke recurrence through 10000, and bounds the omitted tail by $4q^{10001}/(1-q)$, with $q=e^{-2\pi/(27\sqrt N)}$, from $|a_n|\le2n$. It uses outward integer rounding and alternating Taylor bounds at rational arguments.

For $\gamma=[4]$ modulo signs, write $T=\gamma-1$. The coefficients of degrees zero through three in the real Mazur–Tate element at 27, after pairing $a$ and $-a$, are $0,9,36,74$. The stabilized correction transferred from level 9 vanishes through degree three modulo three, since $1+\gamma^3+\gamma^6=T^6\bmod3$. The unit-root scalar is a unit. Thus the cyclotomic series has $\mu=0,\lambda=3$. By [Skinner–Urban, Theorem 3.6.9](https://www.math.columbia.edu/~urban/eurp/MC.pdf#page=45), whose prime convention in §2 is odd and whose integral image and ramification hypotheses were checked above, and [Mazur–Rubin, Theorem 7.7](https://www.math.uci.edu/~krubin/preprints/organization.pdf#page=22), the minimal residual dimension is at most three, since the determinant of a size-$d$ minimal differential modulo three is divisible by $T^d$. The three points force equality. Kummer theory gives rank three and $B_{\mathbf Q}=0$. This is independent of any blanket finiteness conjecture.

**Analytic rank.** The sign and the [Gross–Zagier–Kolyvagin implication](https://math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=50) show the analytic order is at least three. Write $c=2\pi/\sqrt N$, $r=201/200$ and $q_j=e^{-cr^j}$. Splitting the Mellin integral at the fixed point gives
$$
 \Lambda'''(1)/2
  =\int_1^\infty\sum_{n\ge1}a_n e^{-cnt}\log^3t\,dt .
$$
On each $[r^j,r^{j+1}]$ use the lower endpoint weight for positive coefficients and the upper one for negative coefficients. Integrating exponentials and telescoping bounds $c\Lambda'''(1)/(2\log^3r)$ below by
$$
  \sum_{a_n>0}\frac{a_n}{n}\sum_{j\ge1}(3j^2-3j+1)q_j^n
 +\sum_{a_n<0}\frac{a_n}{n}\sum_{j\ge0}(3j^2+3j+1)q_j^n.
$$
The script truncates to $n\le1000$ and $cr^j<200$ with a rounded cutoff, losing less than one scaled unit in total. Indeed $c>0.046$, so $q_j\le (1.046)^{-1}(1+0.046/200)^{-j}$, and the $1001$-st power of the latter geometric ratio is below $4/5$. The weighted geometric series sums to $(1+4x+x^2)/(1-x)^3$, giving an omitted $n$-tail below $1/2$. At the first omitted $j$ the exponent is at least 200 and subsequent increments exceed one, so the other tail is below $1/2$ even allowing that index to be 10000. The certified lower bound is **98331661** after subtracting one. In particular the third derivative is nonzero. This certifies analytic rank three at the base.

With [BSD Orientation, Lemma 2.5](../../text/bsd/BSD_Orientation.txt#L824-L872) and its local hypotheses, each nontrivial primitive twist at the two displayed fields is nonzero by (*) and the unit comparison. The analytic order then stays three in all subfields. This additional conclusion uses the determinant-to-symbol comparison at $p=3$. The orders and structures in §1 need only the arithmetic calculation.

## 6. Reproducing the two triples

Take $P,Q,R,P-Q,P+R,Q+R$ in this order. The three other points are $(6,11),(3,-6),(2,-1)$, so all six are integral. For $m=\#E(\mathbf F_\ell)$, let $t=-x/y$ and $d(mS)>0$ be the denominator defined by $x(mS)=a/d(mS)^2$ in lowest terms. As in [§8.3](../../text/bsd/BSD_Orientation.txt#L2058-L2084), the squared units on the diagonal of the tame pairing are
$$
 \left(t(mS)/d(mS)\right)^2\equiv
 \frac{-1}{\psi_{m-1}(S)\psi_{m+1}(S)}\pmod\ell .
$$
The equality $d(mS)=|\psi_m(S)|$ uses the integral identity of the cubical line bundle and the trivial component groups. The division polynomial formula for $x(mS)$ then gives the residue. Raising the six units to $(\ell-1)/3$ gives cube roots of unity. Send $1,\epsilon,\epsilon^2$ to $0,1,2$, with $\epsilon$ specified in the table. Polarization in characteristic three, using the minus sign on the fourth point, gives the six upper entries of the symmetric matrix, up to one common nonzero scalar per prime. Any factor from multiplying by $m$ is a unit square.

| $\ell$ | $m$ | $\epsilon$ | Six squared units | $11,12,13,22,23,33$ |
|---:|---:|---:|---|---|
| 61 | 77 | 13 | 14, 34, 60, 52, 20, 47 | 1, 2, 1, 0, 2, 0 |
| 139 | 154 | 42 | 96, 57, 49, 49, 11, 112 | 2, 0, 2, 0, 2, 2 |
| 337 | 352 | 128 | 316, 158, 4, 79, 253, 295 | 2, 0, 0, 1, 0, 2 |
| 73 | 74 | 8 | 70, 8, 16, 25, 50, 16 | 0, 2, 1, 0, 0, 2 |
| 109 | 127 | 45 | 89, 102, 108, 84, 66, 100 | 2, 0, 2, 2, 1, 0 |
| 223 | 236 | 39 | 146, 2, 127, 19, 217, 36 | 1, 1, 1, 0, 1, 2 |

Both triples pass (*). For the first,
$H(U,V)=\left(\begin{smallmatrix}1&1&0\\0&1&0\\0&1&1\end{smallmatrix}\right)$.
For the second $UV=VU$. This verifies all finite inputs in §§1–4. For a direct resolution of the remaining ambiguity in the second row one needs the matrix $W$ in (1), equivalently a suitable component of the **second-order** Selmer deformation. No such computation is asserted here.
