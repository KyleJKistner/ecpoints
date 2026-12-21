# A route to a linear upper count for all solvable degree-30 fields

**Status.** This is a proposed strengthening of [Solvable Count §8](../../text/degrees/Solvable_Count.txt#L420-L499) using published estimates and a recent general torsion bound. It is independent of the announced general multiplicity and Malle results in that paper's §9. It should be checked alongside the original proofs of its §§1–5. Only §1 of this note is needed for degree 30. The later sections address all degrees satisfying $4\nmid n$.

Use the notation of the draft. All absolute degrees are bounded by a fixed $M$ in the field counts under induction. Write $A=3/2-1/(12M)$, $D_K=|\operatorname{Disc}K|$, $\delta(L/K)=N\mathfrak d_{L/K}$. The proposed general strengthening is

$$
 N_K(n,Y)\ll_{M,\epsilon} D_K^{A(n-1)+\epsilon}Y
 \qquad (4\nmid n,\ n[K:\mathbf Q]\le M).
$$

Here $N_K$ counts $K$-isomorphism classes of fields with solvable relative normal closure and $\delta\le Y$. For fixed $k$, $4\nmid n$ and $2\mid n$ or $3\mid n$, the **entire** solvable degree-$n$ family has size $\asymp_{k,n} X$ in absolute discriminant order. The lower bound follows by fixing a solvable base of degree $n/2$ or $n/3$ and varying its quadratic or $S_3$ cubic extensions by [Bhargava–Shankar–Wang, Theorem 1](https://arxiv.org/pdf/1512.03035#page=2), with bounded multiplicity. A cyclic base of any given degree can be obtained using a fresh split congruence prime in a cyclotomic field unramified in the fixed base.

## 1. A short independent check for degree 30

The point of [the original audit §1](../../AUDIT.md) is that a solvable prime step of degree $p\ge5$ has upper count $\ll (D_KY)^\epsilon D_K^{p/2}Y$. This suffices before the last quadratic step. It leaves a loss $Y^\epsilon$ when a **quintic** is the last step. Only the group $\mathbf F_5\rtimes\mathbf F_5^\times$ reaches that endpoint. The following calculation removes the loss.

### The prime five

A solvable quintic field is primitive. Its normal closure has affine group $C_5\rtimes C_h$ with $h\mid4$. For $h<4$ the original audit's exponent $(2+h/2)/4$ is strictly below one for $h=2$, and the cyclic case follows by class field theory from the conductor and class number bounds. These yield $\ll D_K^{5/2+\epsilon}Y$.

For $h=4$ let $C/K$ be the cyclic quartic quotient of the normal closure $N/K$. At a tame prime, if inertia has nontrivial multiplier, an affine generator fixes one point and is conjugate to its multiplier. Its quintic index equals the index of its projection on the regular four-letter action. In particular **$N/C$ is unramified at this prime**. A nonidentity translation has index four. Let $\mathfrak a$ be the product of tame translation primes outside fixed small residue characteristics. Then

$$
 \delta(C/K)(N\mathfrak a)^4\ll Y.
$$

Wild and excluded primes cost bounded factors by local finiteness. For a fixed $\mathfrak a,C$ the possible cyclic degree-five extensions $N/C$ are at most

$$
 \ll 5^{4\omega(\mathfrak a)} |\operatorname{Cl}(C)[5]|.
$$

Indeed there are at most four primes of $C$ above each translation prime, with at most five possible unit characters at each. After prescribing those and the finitely many exceptional restrictions the ratio of two characters is unramified. Omitting all multiplier primes from this cost is essential. The normal closure yields at most a bounded number of quintic fields.

By [Lemke Oliver–Zaman, Corollary 1, p. 2](https://arxiv.org/pdf/2502.03464#page=2), uniformly for $[C:\mathbf Q]\le M$ one has

$$
 |\operatorname{Cl}(C)[5]|\ll_M D_C^{1/2}
   =D_K^2\delta(C/K)^{1/2}.
$$

Indeed their remaining factor is bounded because the rank of the unit group is at least that of any proper subfield and $(\log\log D_C)^{3[C:\mathbf Q]/2}/\log D_C$ is bounded for large $D_C$. The finitely many small discriminants can be included by increasing the constant.

The number of cyclic quartic $C/K$ with $\delta(C/K)\le T$ is $\ll D_K^{1/2+\epsilon}T^{1/2}$, again **without any loss in $T$**. The tame unit supports of orders two and four are ideals $\mathfrak b,\mathfrak c$ with $(N\mathfrak b)^2(N\mathfrak c)^3\le T$. The choices at such primes number at most $2^{\omega(\mathfrak c)}$ for fixed supports. The choices at fixed small primes and infinity cost bounded factors. The unramified ambiguity costs at most $h(K)$. Count $\mathfrak b$ by the uniform ideal bound $\ll D_K^\epsilon T^{1/2}(N\mathfrak c)^{-3/2}$ from [All Degrees §6](../../text/degrees/All_Degrees.txt) or the proof of [Lemke Oliver–Wang–Wood, Lemma 5.8](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/average-size-of-3torsion-in-class-groups-of-2extensions/6AABE169B5BA8192FE036455DE4F806F). The remaining series is bounded by $\zeta_K(3/2)^2$. This proves the claimed count.

For each $\mathfrak a$ put $T\asymp Y/(N\mathfrak a)^4$, skipping empty ranges. Summing $D_K^2T^{1/2}$ over $C$ and then over supports gives

$$
 \ll D_K^{5/2+\epsilon}Y
 \sum_{\mathfrak a\ {\rm squarefree}}
       \frac{5^{4\omega(\mathfrak a)}}{(N\mathfrak a)^4}
 \ll_M D_K^{5/2+\epsilon}Y.
$$

The last series is bounded by $\zeta_K(4)^{625}$. No dyadic $Y^\epsilon$ remains. Merely inserting a divisor-bound loss in the original computation would not imply this conclusion.

### Sum over prime steps

Every maximal chain in a solvable extension of squarefree degree has prime-degree steps, because a primitive solvable action has prime-power degree. For degree $30$ the exponents $C_q$ in the relative bounds $\ll D_K^{C_q+\epsilon}Y$ for $q=2,3,5$ are respectively $1/2,4/3,5/2$, by [Lemke Oliver–Wang–Wood, Lemma 5.8 and Corollary 3.2](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/average-size-of-3torsion-in-class-groups-of-2extensions/6AABE169B5BA8192FE036455DE4F806F), the elementary cyclic cubic count and the preceding proof. For $q\ge7$ use the original audit §1 with strict saving in the power of $Y$, giving $C_q=q/2$. Each $q-C_q>1$. In absolute discriminant order a last step over $K$ therefore costs $\ll XD_K^{-q+C_q+\epsilon}$. Induct on the number of prime steps using the previous $O(Z)$ count for $D_K\le Z$. The dyadic sums converge. There are only finitely many orders.

This proves an $O(X)$ upper bound for all solvable degree-$30$ fields, even for the order with last step $5$, and equally for any fixed squarefree degree. It already suffices for the proposed positive lower shares of ranks $0,1,2,7$ of $333\mathrm d1$ across the entire solvable degree-$30$ family, subject to the separate lower construction. It has no implication for nonsolvable degree-$30$ fields.

## 2. Reducing the other degrees to two finite exceptions

For the stronger assertion use Theorem A of [Solvable Count §§1–5](../../text/degrees/Solvable_Count.txt) as the strictly sub-$3/2$ induction bound on **all** smaller bases, regardless of their divisors. As in its §8 take a maximal proper intermediate base, allowing the initial field itself. For the primitive top degree $q$ it suffices to bound the count over the current base $K$ by $\ll D_K^{C_q+\epsilon}Y$ with

$$
 q-C_q>A,\qquad C_q\le A(q-1).
$$

Indeed if the previous base has degree $a$ over $k$ and $T=\delta(K/k)$, then $D_K=D_k^aT$. Apply the bound with $Y$ replaced by $Y/T^q$ and sum against the Theorem A count for $K$ by dyadic subdivision. The exponent on $D_k$ is at most $A(a-1)+a A(q-1)+\epsilon$. The strict inequality absorbs the losses. In the remaining primitive estimates we suppress $(D_KY)^\epsilon$ **only** where the resulting $Y$ exponent is strictly below one.

The degrees $2,3,5$ are covered by §1. For $q=p^a\ge5$ with at least two nonzero dual orbits, the geometric-mean argument in Solvable Count §4 gives
$C_q=(A+1/2)(q-1)/2-A$ with $Y$ exponent at most $(A+1/2)/2<1$. With one nonzero dual orbit and $p\ge5$, $q\ge7$, the scalar projection there gives
$C_q=A((q-1)/(p-1)-1)+q/2$, with $Y$ exponent at most
$1/2+\max(A/(p-1),2/(q-1))<1$. Both sets of required inequalities follow by substitution. Higher powers of two cannot occur under $4\nmid n$.

Suppose now $q=3^a\ge27$ and the single-orbit action is semilinear. Use the argument of Solvable Count §5 with cyclic field-automorphism quotient of order $m\mid a$. For trivial projection the minimum nontrivial affine index to use is $(q-1)/2$, attained by $-1$; for nontrivial projected order $j$ use $(q-\sqrt q)(1-1/j)$ by the fixed-point average. The same counts yield

$$
 C_q=(q+m)/2,\qquad
 \theta_q=\tfrac12+\max\left(\frac{2+m/2}{q-\sqrt q},\frac2{q-1}\right)<1 .
$$

The first fraction decreases when bounded using $m\le\log_3 q$ for $q\ge27$. This is within the required range. For clarity the field-automorphism quotient of discriminant $T$ costs $\ll D_K^{1/2}T^{2/m}$, a lift through the scalar kernel costs $\ll D_K^{m/2}T^{1/2}$, and an affine lift by the dual orbit costs $\ll D_K^{(q-1)/2}Y^{1/2}$. Additional support costs $\ll (Y/T^{(q-\sqrt q)/m})^{2/(q-1)}$ up to the suppressed losses.

The linear stabilizer is transitive on nonzero vectors by equality of fixed-point counts on the dual, so the affine group is doubly transitive. [Passman, Theorem I, p. 555](https://msp.org/pjm/1968/26-3/pjm-v26-n3-p14-p.pdf#page=1) leaves only $q=9,81$ in characteristic three for the solvable nonsemilinear case. The translation group in the semilinear realization is exactly the original minimal normal subgroup, by the $3$-part of the semilinear linear group order and minimality as in the draft.

## 3. The nine-letter exception

Write $H\le\mathrm{GL}_2(3)$ for the stabilizer, transitive on eight nonzero vectors, $B/K$ the quartic projective orbit field and $C/K$ the degree-eight dual orbit field. The kernel from $H$ to its projective image is central of order at most two. At tame primes beyond the fixed exceptional set, let $U,V,W,Z$ denote the norms of the products of primes with the following projective inertia types. Use $R$ for the norm of the additional support where the projective action is trivial and affine inertia nontrivial.

| Type | Projective index | Lower bound on affine index |
|---|---:|---:|
| $U$ a three-cycle | 2 | 4 |
| $V$ a transposition | 1 | 3 |
| $W$ two transpositions | 2 | 6 |
| $Z$ a four-cycle | 3 | 7 |
| $R$ trivial | 0 | 4 |

The three-cycle lifts to a unipotent matrix or its negative. The transposition lifts to a diagonalizable matrix of eigenvalues $1,-1$. The last two nonidentity projective types lift to nonsplit matrices of orders four and eight. An affine map has index at least that of its linear part by averaging fixed-point counts of powers. Extra inertia with scalar part trivial or $-I$ gives the last row. In particular

$$
  U^4 V^3 W^6 Z^7 R^4\ll Y.
$$

For an imprimitive projective group, $B/K$ is a quadratic tower. Its count up to relative discriminant $T$ is $\ll D_K^{3/2+\epsilon}T$ by the quadratic bound twice and the convergent dyadic sum. The group has no three-cycle. The indices give $T^{7/3}R^4\ll Y$ on dyadic ranges. After choosing $B$ and the extra support, the scalar ambiguity costs $\ll D_K^{1/2}$, and the affine lift costs $\ll D_K^4Y^{1/2}$ by [Solvable Count Lemma 2.1](../../text/degrees/Solvable_Count.txt#L127-L163). Thus $C_9=6$, $\theta_9\le1/2+3/7<1$.

For the primitive quartic image $A_4$ or $S_4$ let $E/K$ denote its cubic resolvent field via the normal four-group. We need a bound retaining the separate costs of transpositions and three-cycles. Work on dyadic ranges for all five parameters.

* The cubic resolvent has discriminant $\ll U^2 VZ$. For $S_3$ resolvent group the quadratic quotient $F/K$ has discriminant $\ll VZ$. The cyclic cubic lift over $F$ is anti-invariant and can ramify away from small primes only over the primes in $U$. Indeed the projected transposition and four-cycle both have inertia order two in $S_3$. There are $\ll U^{1+\epsilon}$ choices of this additional support. For fixed unit restrictions, the unramified ambiguity costs at most $|\mathrm{Cl}_{F/K}[3]|$. An anti-invariant class character is determined on the relative class group since $x/\overline x$ lies there and its value is twice the additive value at $x$. Apply [Lemke Oliver–Wang–Wood, Corollary 3.2](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/average-size-of-3torsion-in-class-groups-of-2extensions/6AABE169B5BA8192FE036455DE4F806F) to the sum over $F$. The total cost for $E$ is $\ll D_K^{4/3} U VZ$ up to suppressed losses. For cyclic cubic resolvents the elementary character estimate suffices with $V=Z=1$.
* Lift to the quartic projective representation using the normal four-group. The stabilizer on the three nonzero dual vectors is the resolvent group, and the dual evaluation of Lemma 2.1 costs $|\mathrm{Cl}(E)[2]|$ times the support loss. Only $W$ is additional support here. For $c=1/(2M)$, [Bhargava et al., Theorem 1.1 and the following bounds](https://arxiv.org/pdf/1701.02458#page=1) give $\ll D_K^{3/2}(U^2 VZ)^{1/2-c}$ for the class cost. The support count adds $W$.
* Choose the $R$ support. Lift through the central scalar subgroup at cost $\ll D_K^{1/2}$ and finally use the affine dual orbit estimate $\ll D_K^4 Y^{1/2}$.

The product, with arbitrarily small losses, is

$$
 D_K^{22/3}Y^{1/2}
      U^{2-2c}(VZ)^{3/2-c}WR .
$$

Each parameter exponent divided by its exponent in $U^4V^3W^6Z^7R^4$ is strictly below $1/2$. Hence $\theta_9<1$ and $9-22/3=5/3>A$. This finishes the nine-letter exception.

## 4. The 81-letter exception

Here $H\le\mathrm{GL}_4(3)$ is solvable and transitive on the 80 nonzero vectors. We give the small group argument explicitly to avoid needing the internal structure of an exceptional entry in a classification table. In counting possible homomorphisms one may enlarge $H$ by adjoining the central scalar $-I$. This preserves solvability and transitivity, and an original transitive image has order divisible by five.

### The group reduction

Every abelian normal subgroup acts through scalars of some extension field of $\mathbf F_3$. Indeed its $3$-part is trivial by irreducibility and the fixed-vector property of a normal $3$-group. Its distinct isotypic components would be permuted by $H$, contrary to transitivity on all nonzero vectors if there were more than one. On a single isotypic component the algebra generated by the abelian group is a finite field. The resulting scalar field is normalized by $H$.

If a nonscalar abelian normal subgroup exists, the field is $\mathbf F_9$ or $\mathbf F_{81}$. The latter gives the semilinear case. In the former the field-linear kernel $H_0\le\mathrm{GL}_2(9)$ has index at most two and its projective image $P$ still has order divisible by five. This image is solvable. Its minimal normal subgroup $D$ is elementary abelian, of prime exponent $2,3$ or $5$ since $|\mathrm{PGL}_2(9)|=720$. A nontrivial $3$-group would force an invariant projective point over $\mathbf F_9$ by the unique common fixed point of its unipotents. The stabilizer of a point has order $72$, impossible. If the exponent is five the Sylow subgroup has order five and is normal. If it is two, $|D|\le4$ because commuting projective involutions preserve the pair of eigenlines of one involution over the algebraic closure. The subgroup fixing both lines sits in a torus and has at most two elements of exponent dividing two. An element of order five thus centralizes $D$, since $|\mathrm{Aut}(D)|$ divides six. Its projective centralizer is the nonsplit cyclic torus of order ten. Indeed its two eigenlines are conjugate and only a map preserving them individually can commute with an element of order five. Consequently $D$ has order two, and $P$ normalizes its involution. The involution has the same eigenline pair, so $P$ lies in the normalizer of that torus and again has a unique Sylow five-subgroup. In its preimage in $H_0$ this Sylow subgroup remains unique since the scalar kernel is central and cyclic and the quotient there is cyclic. Thus $H$ normalizes a group of order five. Its action on $\mathbf F_3^4$ is irreducible since $3$ has order four modulo five. The generated field is $\mathbf F_{81}$ and again we are semilinear.

In the remaining case every abelian normal subgroup lies in the scalar group $Z=\{\pm I\}$. Take the inverse image $R$ of a minimal normal subgroup of $H/Z$. The quotient $R/Z$ is elementary abelian. Since $R$ cannot be abelian, its commutator pairing into $Z$ is nontrivial, forcing the quotient to be a $2$-group. The pairing is nondegenerate because the center of $R$ is abelian normal and equals $Z$. Representatives of the cosets of $Z$ in $R$ are linearly independent in $\operatorname{End}_{\mathbf F_3}(\mathbf F_3^4)$, being eigenvectors for conjugation by $R$ with distinct eigencharacters. Hence $\dim_{\mathbf F_2}(R/Z)$ is two or four. In dimension two, an element of order five acts trivially on $R/Z$ and hence also on $R$, as the kernel on automorphisms fixing the quotient and center embeds in $\operatorname{Hom}(R/Z,Z)$. Its linear centralizer is the cyclic group $\mathbf F_{81}^\times$, which cannot contain $R$. The dimension is therefore four.

The representatives now span the full matrix algebra, so the centralizer of $R$ in $H$ is $Z$. Every automorphism by conjugation acting trivially on $R/Z$ differs from the identity by a functional into $Z$, and that functional is inner by the nondegenerate commutator pairing. Hence $H/R$ acts faithfully on $R/Z$. The square map $xZ\mapsto x^2$ is a nondegenerate quadratic form over $\mathbf F_2$ with the commutator as polar form. There are five or nine nonzero singular vectors. For instance an orthogonal splitting into two nonsingular planes gives either three or one zero in each plane including the origin, and counting equal values on the two planes gives six or ten zeros. An element of order five acts irreducibly in dimension four over $\mathbf F_2$, so all its nonzero orbits have size five. There must be **five** nonzero singular vectors, spanning the space by irreducibility.

It follows that $H/R$ acts faithfully on five letters, transitively even after restriction to the original image. The module $R/Z$ is the quotient of the five-letter permutation module by its constant line, via the map sending coordinate vectors to the five singular vectors. It is also a direct summand since five is odd. This supplies the small orbit needed for the count.

### Counting the lifts

Let $F/K$ be the five-letter field. A nonidentity affine transformation of 81 letters fixes at most 27 letters and has index at least 27. The projected index on five letters is at most four. If $\mathfrak a$ is the additional tame support invisible in the five-letter action, then

$$
    \delta(F/K)\ll Y^{4/27},\qquad N\mathfrak a\ll Y^{1/27}.
$$

Count $F$ by Theorem A, at cost $\ll D_K^{4A}Y^{4A/27}$ up to arbitrarily small losses. The fixed projection and support admit at most $\ll D_K^{5/2}Y^{2/27}$ lifts through $R/Z$, by the direct summand and Shapiro over $F$. More explicitly, choose one possible lift. Differences of other lifts are cocycles in $R/Z$ unramified outside the support. Their classes inject into the permutation-module cohomology, and the number of coboundaries per class is bounded. The ordinary character count over $F$ applies. The central scalar lift costs $\ll D_K^{1/2}$. For fixed linear part, the transitive 80-letter dual orbit field has relative discriminant $\ll Y$, so the affine lift costs $\ll D_K^{40}Y^{1/2}$. Including the support count gives

$$
  C_{81}=4A+43,\qquad \theta_{81}=\tfrac12+(4A+3)/27<1 .
$$

Both required base inequalities hold. This finishes the proposed extension to every $4\nmid n$.

**Limits.** The most exposed new points for review are the absence of an extra $Y^\epsilon$ in §1, use of the *relative* three-torsion sum in §3 and the normalizer and module identifications in §4. The argument leaves the primitive quartic top step in degrees divisible by four open. The degree-$30$ conclusion needs none of the projective nine-letter or 81-letter analysis, and no multiplicity conjecture.
