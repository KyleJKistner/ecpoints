# More primitive fields with several independent new points

**Research note for review.** The field counts here are proposed deductions. Their algebraic and counting arguments are written out below. Selected polynomial and height inequalities are checked in Lean. None of the counts requires BSD, a parity conjecture or GRH. The two stronger full-linear-system estimates have separately stated hypotheses.

Fix $E/\mathbf Q$. Let $N_{E,d,r}(X)$ count degree-$d$ fields $F$ up to isomorphism, $|\operatorname{Disc}F|\le X$, normal closure group $S_d$ in its natural action, with $\operatorname{rank} E(F)-\operatorname{rank} E(\mathbf Q)\ge r$. All constants may depend on $E,d,r$. The group condition excludes gains inherited from proper subfields. These are existence and lower-count results. They are compatible with zero limiting proportion.

## 1. Proposed improvements

The starting points are [Primitive Growth, Theorems A–C](../../text/distribution/Primitive_Growth.txt) and [Forced Tail §§1–6](../../papers/rank-distribution/Forced_Tail.pdf). In particular the use of a curve with independent maps, the trace argument, the two-prime count, the discriminant degree and the idea of imposing a derivative at a closed point all occur in those drafts.

For **every** $E$ and every **even** $d\ge4$ the first bound below is proposed. The second starts at degree eight.

$$
 N_{E,d,2}(X)\gg \frac{X^{1/(d+2)}}{(\log X)^2}.
$$

For even $d\ge8$ there is also the bound
$$
 N_{E,d,2}(X)\gg \frac{X^{z/(2d+4)}}{\log X},
 \qquad z=2\left\lfloor\frac{d-2}{4}\right\rfloor .
$$

Use the better of the two bounds. If the fixed-curve uniformity hypothesis in §5 holds, the exponent is $s/(2d+4)$ without the logarithmic divisor, where $s=3$ for $d=4$ and $s=d-2$ for even $d\ge6$. Under subpower class-group 2-torsion one can subtract an arbitrary $\epsilon>0$ from that exponent instead.

| $d$ | Best quoted power from A or C | New power | New log divisor | New power under uniformity |
|---|---:|---:|---:|---:|
| 4 | $1/7$ | $1/6$ | $(\log X)^2$ | $1/4$ |
| 6 | $1/9$ | $1/8$ | $(\log X)^2$ | $1/4$ |
| 8 | $1/11$ | $1/10$ | $\log X$ | $3/10$ |
| 10 | $3/26$ | $1/6$ | $\log X$ | $1/3$ |
| 12 | $2/15$ | $1/7$ | $\log X$ | $5/14$ |
| 14 | $5/34$ | $3/16$ | $\log X$ | $3/8$ |

Section 6 gives an extension for arbitrary fixed $r$ and sufficiently large $d$, including even $d$. Section 7 uses a known genus-two curve to handle an important special family with better powers.

## 2. A lower genus curve with two maps to the prescribed $E$

Write $E:y^2=x^3+Ax+B$ with $4A^3+27B^2\ne0$. Choose any $m\in\mathbf Q^\times$ avoiding the zeros of
$$
 m^8+18Am^4+108Bm^2-27A^2.
$$
This excludes at most eight more slopes. Take an ordered triple of abscissas $x,y,z$ cut out on $E$ by a line of fixed slope $m$ and variable intercept $t$. In the following formulas $y$ is a **second abscissa**. The corresponding ordinate is $my+t$.

Write $z=m^2-x-y$, $S=xy+(x+y)z$. Viète's relations give
$$
 2mt=A-S,\qquad xyz=t^2-B,\qquad
 (A-S)^2=4m^2(B+xyz).
$$
The last equation defines an affine plane curve. Its homogenization $C$ is a smooth plane quartic. Here is a direct check.

1. On the affine curve the partial derivatives of the left side minus the right side are $4m(x-z)(t+my)$ and $4m(y-z)(t+mx)$. If both vanish then the triple is constant or there is a repeated root with ordinate zero. A triple root has $x=y=z=m^2/3$ and forces the excluded slope equation. A repeated root with ordinate zero would be a repeated root of $X^3+AX+B$, impossible.
2. In homogeneous coordinates $[x:y:u]$ put $z=m^2u-x-y$. The leading two terms as a polynomial in $u$ are
$$
 (x^2+xy+y^2)^2-2m^2(x^3+y^3)u.
$$
The two points $P,Q=[1:\zeta_3^{\pm1}:0]$ have nonzero transverse derivative $-4m^2$. They are conjugate over $\mathbf Q$ and the line at infinity cuts out $2P+2Q$. Thus $B_0=P+Q$ is a rational divisor of degree two. There is no need to assume that either point is rational.

Smoothness over $\overline{\mathbf Q}$ implies geometric integrality by Bézout. Adjunction gives genus 3 and $K_C\sim2B_0$. The three root projections define maps $\phi_i:C\to E$ over $\mathbf Q$ by $(x_i,mx_i+t)$, extended by properness. A generic point of $E$ leaves the other two intersections distinct, giving exactly two ordered choices. Each map therefore has degree 2. Their sum is zero by the collinear group law. The degree pairing for $\phi_1,\phi_2$ is
$$
 \begin{pmatrix}2&-1\\-1&2\end{pmatrix},
$$
since $\phi_1+\phi_2=-\phi_3$ has degree 2. It is positive definite.

**Prior art.** This is a member of [Mestre's symmetric plane quartics, §§1–2](https://arxiv.org/pdf/1002.4751#page=1). Indeed write $T_1=x+y+z=m^2u,\ T_2=S,\ T_3=xyz$. Substitution gives the coefficients $( (A^2-4m^2B)/m^8,-2A/m^4,-4,1 )$ in his basis $T_1^4,T_1^2T_2,T_1T_3,T_2^2$. The two elliptic factors are part of the known geometry. This direct specialization to a prescribed curve also covers $j=0,1728$. The proposed improvement lies in applying the smaller genus and rational bitangent to the draft's number-field counts.

## 3. A pencil with the right monodromy and two large marked primes

For $d=2h\ge4$ take $D=hB_0$. At $d=4$ the complete system is the plane embedding. For $d\ge8$ very ampleness follows from $\deg D\ge 2g+1$. At $d=6$ Riemann–Roch gives $h^0(D)=4$. The map is base-point free and separates tangent directions, since failure at a geometric point $R$ would require $2R\sim D-K_C\sim B_0$. This would give a degree-two pencil on a nonhyperelliptic curve. The map is birational, since the canonical sections multiplied by the section of $B_0$ already separate on the complement of $B_0$. In all degrees $1$ as a rational function represents a section vanishing at precisely $hP+hQ$.

Take a general rational pencil through that section. To justify the word “general”, the incidence of a point of $C$ and a hyperplane containing its tangent line is an irreducible projective bundle. Its image is a hypersurface because each nonzero section has finitely many zeros. The map to the image is generically étale in characteristic zero. Higher contact would allow the point to move infinitesimally with the hyperplane fixed. At ordinary contact the tangent hyperplane to the dual hypersurface is evaluation at that point, by differentiating the incidence. Two distinct general tangencies would then have identical point images, excluded by birationality. The exceptional contacts form a set of codimension at least two in section space. A general line through the chosen section avoids that locus away from the chosen endpoint. Its other generator can avoid both $P,Q$. All these conditions are open over $\mathbf Q$ and rational choices are dense.

Thus the finite branch loops are transpositions and generate the geometric group, as the loop at infinity is the inverse product. Connectedness gives transitivity. A transitive group generated by transpositions is $S_d$. Infinity is a rational branch value.

Apply the two-prime construction in *Primitive Growth* §3. For clarity, at a finite branch value $\beta$ choose a ramified preimage. Choose distinct primes $p,q\in[H,2H]$ splitting completely in a fixed Galois field of definition of the marked data and outside all exceptional reductions. Take $t=a/p$ with $p\nmid a$ and $v_q(a-p\beta)=1$ in a selected embedding. In an interval of length $10H$, three successive candidates modulo $q$ suffice. At most one fails each condition. A fixed translation of the interval avoids the real branch values. At $p$ and $q$ the local branch equation has the form $z^e U(z)=b$ with $U(0)$ a unit and $v(b)=1$. Preparation gives an Eisenstein factor and ramification. For the local argument compare [Bilu with Gillibert, §§5–7](https://arxiv.org/pdf/1606.02341#page=8).

There are $\gg H^2/(\log H)^2$ ordered prime pairs by Chebotarev. A parameter recovers $p$ from the denominator and admits boundedly many $q$ by the norm of the fixed expression $a-p\beta$, after clearing denominators. Hilbert exceptions are thin. On a rational line the $O(H)$ bound suffices, or use the weaker affine-box estimate $O(H^{3/2}\log H)$ on numerator and denominator. The rank exceptions are finite by §5. The field discriminant is $O(H^{2d+4})$ by §5, so every field realizes only boundedly many marked pairs. This proves the first estimate.

## 4. More parameters by prescribing a derivative

We adapt *Primitive Growth* §§5–7, retaining its prime-norm idea. Take $d\ge8$ even and $z=2\lfloor(d-2)/4\rfloor$. Choose one closed point $Z$ of degree $z$ on $C$, writing $Z_i$ for its geometric points. For even $z\ge4$ use Hilbert irreducibility on a base-point-free pencil in $|(z/2)B_0|$, avoiding the finitely many excluded points below. When $z=2$ take $Z=B_0$. We deliberately use **even** $z$. The plane model need not supply a point of every odd degree.

* If $d\equiv2\pmod4$, let $D_0=B_0$. Here $z\ge4$. For general $Z_i$, $h^0(D_0+Z_i)=1$ and $h^0(D_0+2Z_i)=2$ by Riemann–Roch, since the residual canonical system at $D_0$ consists only of $P+Q$. Also $h^0(P+2Z_i)=h^0(Q+2Z_i)=1$. Otherwise the tangent at $Z_i$ would go through $P$ or $Q$, a finite set by separability of projection from those points. A nonconstant $f_i$ in $H^0(D_0+2Z_i)$ therefore has simple poles at both $P,Q$ and a double pole at $Z_i$. Exclude fixed points of every nonidentity automorphism of $C_{\overline{\mathbf Q}}$ when choosing $Z$, a finite exclusion since $g=3$.
* If $d\equiv0\pmod4$, let $D_0$ be a rational hyperplane divisor disjoint from $Z$. Riemann–Roch gives $h^0(D_0)=3$, $h^0(D_0+Z_i)=3$ and $h^0(D_0+2Z_i)=4$. Choose $f_i$ with the double pole at $Z_i$. The canonical system already embeds off $Z$ after multiplication by the section of $2Z$.

In $|D_0+2Z|$ take the span of $H^0(D_0)$ and all $f_i$. The span is defined over $\mathbf Q$ by Galois invariance of the sum of the spaces. It has dimension $z+a$ as a vector space, where $a=h^0(D_0)$. Its double coefficients map onto $H^0(Z,\mathcal O_Z)$ after choosing compatible local parameters, and each simple coefficient is a fixed multiple of the corresponding double coefficient. The series has no base points. In the first case a hypothetical map of degree $k>1$ to the normalization of the image must have the fibres over the images of $P,Q$ contained in $\{P,Q\}$, by intersecting the pole sets of two $f_i$. No $Z_i$ can lie in them. Its own fibre is then a singleton by the pole of $f_i$. Thus $k$ divides 2 and the associated involution fixes $Z_i$, excluded by construction. Both cases give birational maps.

For a base-point-free birational series of projective dimension at least two in characteristic zero the generic section has group $S_d$. Over the open embedding locus, ordered distinct pairs of zeros form an irreducible projective bundle over ordered distinct points. This gives double transitivity since general sections avoid the finite exceptional locus. A general tangent hyperplane gives a transposition by the dual incidence argument of §3 on the same open set. It avoids the exceptional images since the dual hypersurface cannot be a hyperplane of sections vanishing at one fixed point, by its varying tangent spaces. This proves the group assertion over both projective parameters and affine vectors.

Let $L=\mathbf Q(Z)$. For primes $2H^z\le p\le4H^z$ splitting completely in the normal closure of the Hilbert class field of $L$, a chosen degree-one prime has an integral generator $\alpha$ of norm $\pm p$ with coordinates $O(H)$ in a fixed integral basis. Dirichlet's unit theorem balances all the logarithms of the archimedean absolute values about $(\log p)/z$. There are $\gg H^z/\log H$ choices of $p$. Lift $\alpha$ through a fixed rational splitting of the leading-coefficient map and vary the $a$ kernel coordinates in an integer box of side $H$, choosing the coefficient of $1$ last.

At the chosen embedding into $\mathbf Q_p$ the zero equation in a local frame is $\alpha+\lambda\alpha u+c u^2+O(u^3)=0$, integral outside fixed exceptions. The final coefficient shifts $c$ by one. At most one choice is forbidden since $p>H$. We obtain an Eisenstein quadratic factor, so $p$ ramifies. After a fixed change of lattice these are $\gg H^{z+a}/\log H$ distinct vectors in a box of side $O(H)$. The full-box Hilbert exceptional bound $O(H^{z+a-1/2}\log H)$ suffices without any uniform sieve for norm-prime vectors. Here and in §3 one may use Cohen's estimate as in [Serre, *Topics in Galois Theory*, Theorem 3.4.4](https://indico.math.cnrs.fr/event/11410/attachments/4760/7351/SerreTopicsGaloisTheory.pdf#page=44). The finitely many exceptional zero divisors for independence cost $O(H)$ vectors. At most $O(H^a)$ selected vectors give a fixed prime, since we fixed one generator and lift per prime. Thus $\gg H^z/\log H$ different ramified primes survive. Each field has boundedly many such primes by the discriminant bound, proving the second estimate.

## 5. Independence, discriminant and full systems of sections

The same arguments apply to any fixed smooth projective geometrically integral $C/\mathbf Q$ of genus $g\ge2$ with $r$ independent maps to $E$ modulo constants. Fix a rational base-point-free linear system of degree $d$ and vector-space dimension $s$ with generic group $S_d$. Put $M=2d+2g-2$.

**Independence.** The degree form $\deg(\sum_i u_i\phi_i)$ is quadratic by the theorem of the square. Its rational matrix is positive definite since a kernel would contain a nonzero integral vector. Write $T_i$ for the sum in $E$ of the images of a divisor in the system. It is constant since pushing forward linearly equivalent divisors preserves their class. For a single degree-$d$ zero $R$ the points $[d]\phi_i(R)-T_i$ have trace zero. Their Néron–Tate Gram matrix divided by a degree-one height on $C$ tends to $d^2$ times the degree matrix. Indeed pull back the degree-one height from $E$ along the individual maps and their pairwise sums. A degree-zero divisor has height $o(h_C)$ by comparison against arbitrarily small positive rational multiples of the degree-one divisor. The canonical height changes the heights by bounded terms for fixed maps. Positive definiteness follows outside a bounded-height set, finite in bounded degree by Northcott. Trace kills no nonzero vector in $E(\mathbf Q)\otimes\mathbf Q$, so this gives $r$ independent new directions. Each exceptional closed point of degree $d$ determines its section up to scaling since it exhausts the divisor.

**Discriminant.** The universal zero scheme over the projective parameter space is finite flat of degree $d$ by properness and the relative Cartier divisor criterion. The determinant of the trace pairing has degree $M$. Restrict to a base-point-free pencil, whose incidence is $C$ and projection is the degree-$d$ map $\pi$. Euler characteristics give $\deg\det \pi_*\mathcal O_C=1-g-d$. The trace determinant is a section of its inverse square. Spread out over $\mathbf Z[1/S]$ and clear fixed denominators. For an étale fibre at a rational parameter of primitive height at most $H$, the field discriminant divides the order discriminant away from $S$. The latter is given by the fixed homogeneous form. At $S$ the field discriminant valuations are bounded by local finiteness in fixed degree. Thus $D_F\ll H^M$, also when using any integral representative of the parameter.

**All sections.** By the full-box thin-set estimate $\gg H^s$ primitive vectors modulo scalar sign of height at most $H$ give $S_d$ fields. A uniform bound for $\#C(F)$ as $F$ runs over degree-$d$ fields bounds repetitions and proves
$$
 N_{E,d,r}(X)\gg X^{s/M}.
$$
Only the fixed curves used need such a bound. [Pacelli, Theorem 1.1](https://arxiv.org/abs/alg-geom/9601004) gives a stronger consequence of Lang's conjecture. For §1 use $s=3$ or $d-2$ by Riemann–Roch.

**Weaker multiplicity input.** It is enough for $X^{s/M-\epsilon}$ that $\operatorname{rank} E(F)=o(\log D_F)$ on the fields used. Each non-torsion trace-zero point has abscissa generating $F$. Otherwise primitivity makes that abscissa rational and the point would lie in a field of degree at most two, hence be rational in $F$, a contradiction. Bounding the discriminant by that of an integral multiple of the abscissa gives $\log D_F\ll_{E,d}1+\widehat h(A)$. The trace-zero lattice therefore has shortest nonzero vector of length $\gg\sqrt{\log D_F}$ in the height norm, absorbing small fields by finiteness. On the universal zero divisor the parameter height comes from an ample line bundle by finiteness. Consequently the first trace-zero point has height $O(\log(2H))$. Torsion in fixed degree is bounded and the first map has bounded fibres. Packing in the lattice bounds repetitions by
$$
 O(1)\left(1+C\sqrt{\frac{\log(2H)}{\log D_F}}\right)^{\operatorname{rank}E(F)}
   =H^{o(1)}
$$
uniformly, since $v\log(1+C/\sqrt v)$ is bounded on $0<v\le M+1$ and the fixed small fields cost only powers of $\log H$.

Subpower 2-torsion in class groups of fields of degree at most $6d$ suffices. Over $L=F(E[2])$ one has $D_L\ll D_F^6$ by the tower formula and local finiteness. The Kummer injection for $E(L)/2E(L)$ uses two copies of the square classes with even valuations outside places over 2 and bad reduction. The unit term has bounded dimension and the remaining dimension is at most $\log_2|\operatorname{Cl}(L)[2]|$ per copy, as in *Primitive Growth* §4.

**External inputs.** See the [separate fixed-curve argument](QuarticDescent.md#quantitative-consequences-on-paper) for the Sernau formalization and a second estimate of the discriminant using a reduced lattice basis. The [uniform Mordell statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/statements/UniformMordellCount.lean#L37-L71) bounds the number of points on a smooth proper geometrically integral curve of genus at least two by a function of genus plus field degree. For a fixed curve $C$ above, base change to $F$ preserves genus and the degree $[F:\mathbf Q]=d$ is fixed. This would give the required uniform bound directly. The [project 08 proof link](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/08-uniform-mordell-count/src/Statements/UniformMordellCountProved.lean#L12-L19) connects the statement to the proof.

The [class-group estimate](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/statements/ClassGroupsAndFields.lean#L114-L133) also provides the weaker input by taking $\ell=2$ and the auxiliary integer arbitrarily large for each of the finitely many degrees at most $6d$. See [project 11](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/11-abc-roth-subspace-class-groups/src/Statements/ClassGroupsAndFieldsProved.lean#L24-L33) and the [external verification record](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/VERIFICATION.md#L95-L112). The statement templates by themselves contain placeholders. The verification record concerns the linked proofs. These other projects have not been replayed here. Even with either external input, the application to the field counts requires the preceding geometric, specialization and multiplicity arguments.

## 6. A growing threshold for either parity of the field degree

Fix any $r\ge2$. Following *Forced Tail* §3 take $r$ pairwise separate scalings of $y^2=x^3+Ax+B$ over one $x$-line. They have equations $y_i^2=x^3+Au_i^4 x+Bu_i^6$. Choose the rational $u_i\ne0$ to keep all nonzero root sets disjoint. Each scaling has its own simple finite branch point, so the geometric square classes are independent. The smooth curve has degree $2^r$ over the line and at most $3r+1$ branch values, including infinity. Tame inertia has order two even at shared branch points. Its genus $g$ therefore satisfies
$$
 g\le G_r=1+3(r-1)2^{r-2}.
$$
The maps to $E$ are independent by separate sign changes. The ratios of the radicands are units with square roots at infinity having constant term one, so the $2^{r-1}$ points there are rational. In particular there is a rational point $P$.

For **every** $d\ge 2G_r+1$ the complete system $|dP|$ embeds the curve. Its generic group is symmetric by §4. Under the fixed-curve uniformity in §5 it gives
$$
 N_{E,d,r}(X)\gg X^{(d+1-G_r)/(2d+2G_r-2)} .
$$
The subpower class-group version subtracts $\epsilon$ from this exponent. This combines the many maps in *Forced Tail* with all the sections in *Primitive Growth*. For fixed $r$ the power tends to $1/2$.

Here are two lower bounds **without a uniformity or class-group assumption**.

1. For $d\ge2G_r+1$, take a general rational pencil in $|dP|$ through the section vanishing along $dP$. The incidence argument of §3 gives simple branching away from infinity and group $S_d$. The same two-prime argument yields $N_{E,d,r}(X)\gg X^{1/(d+G_r-1)}/(\log X)^2$. This includes even degrees.
2. For $d\ge6G_r-2$ one has
$$
 N_{E,d,r}(X)\gg
 \frac{X^{(\lfloor d/2\rfloor-G_r+1)/(2d+2G_r-2)}}{\log X}.
$$
For the proof let $z=\lfloor d/2\rfloor-g+1\ge2g$. Choose a closed point $Z$ of degree $z$ avoiding the fixed points of nontrivial automorphisms, by Hilbert irreducibility in a pencil from $|zP|$. Choose a rational effective canonical divisor $K_0$ disjoint from $P$ and $Z$, using base-point freeness. Put $D_0=K_0$ for even $d$, $K_0+P$ for odd $d$. Both $H^0(D_0)$ have dimension $g$. For each geometric $Z_i$, in the even case the dimensions for $D_0+Z_i,D_0+2Z_i$ are $g,g+1$. Choose an extra function with a double pole. In the odd case $H^1(D_0)=0$ gives both principal-part coefficients freely. Choose a double pole with nonzero simple coefficient in the differential obtained by multiplying by the fixed differential of divisor $K_0$. By the residue theorem there must be an opposite residue at $P$, so the new section removes the base point at $P$. Make these choices over the residue field and use all conjugates.

This produces the same series and derivative relation as in §4. On a dense open set its map projects to the canonical map. If that map has degree two, a factorization of degree greater than one must have the hyperelliptic involution as deck transformation. A function with its only extra pole at $Z_i$ excludes this provided its partner is outside $D_0$ and $Z_i$ is not a fixed point. Impose that finite avoidance when choosing $Z$ and $K_0$. Otherwise the canonical map is already birational. Section 4 gives $H^z/\log H$ distinct fields up to a constant, and §5 gives the discriminant bound. Replace $g$ by its upper bound to obtain the displayed power. For fixed $r$ the exponent tends to $1/4$.

## 7. Genus two when a rational 2-torsion model is available

Suppose $E:v^2=f(X)=X(X^2+aX+b)$ with $ab(a^2-4b)\ne0$. Put $c=b/a$ and consider
$$
 X=-c-u^2/c,\quad v^2=f(X),\qquad
 \phi_1=(X,v),\quad
 \phi_2=\left(\frac{-cX}{X+c},\frac{cuv}{(X+c)^2}\right).
$$
The sign of the second ordinate is immaterial. This is [Rubin–Silverberg, Corollary 3.3](https://arxiv.org/pdf/math/0010056#page=5) in different coordinates, with their parameter equal to $au$. Compare also [Howe, Leprévost and Poonen, Proposition 4](https://arxiv.org/pdf/math/9809210#page=8). Indeed $f(-c)=-c^3\ne0$, so the sextic in $u$ is squarefree. The smooth completion has genus two. Substitution proves the second map, and $u\mapsto-u$ changes its sign while fixing the first, giving independence modulo constants.

For even $d\ge6$ use the very ample system $|(d/2)K_0|$ where $K_0$ is the sum of the two points at infinity. This gives, without uniformity,
$$
 N_{E,d,2}(X)\gg X^{1/(d+1)}/(\log X)^2 .
$$
For even $d\ge6$ the derivative version gives $X^{z/(2d+2)}/\log X$ with $z=2\lfloor(d-2)/4\rfloor$. Use $D_0=K_0$ or $2K_0$ according as $d-2z=2$ or 4. In the former case use the canonical calculation in §6. In the latter $H^1(D_0)=0$, so the two coefficients can be prescribed. Each system contains the hyperelliptic function and a function with a double pole at $Z_i$ but no pole at its partner, hence is birational. Take $Z$ from a pencil of degree $z$ if $z\ge4$ or from a nonsplit fibre of the hyperelliptic map if $z=2$, avoiding the Weierstrass points and infinity.

**Quartic fields.** The system $|2K_0|$ alone would factor through the hyperelliptic map. Instead let $Z$ consist of the two Weierstrass points $u^2=-c^2$. Use $|K_0+Z|$ with basis $1,u,v/(u^2+c^2)$. These sections separate a dense open set and have no base points. Their map is immersive. Away from infinity use $u$ at nonbranch points, the third function at the other branch points, and its reciprocal at $Z$. At infinity use $1/u$. The general pencil therefore has group $S_4$ by the tangent incidence argument. Applying §8 gives
$$
 N_{E,4,2}(X)\gg X^{1/5}/(\log X)^2 .
$$
The revised target for this family is $X^{1/5}/\log X$. The [follow-up review](PrimitiveReview.md#forcing-a-quadratic-branch-in-the-genus-two-quartic-case) gives the sharpening by forcing a quadratic branch. The displayed bound records the earlier result to which that review refers. In all these even degrees the full-system power under uniformity is $(d-1)/(2d+2)$, in particular $3/10$ for quartics. The subpower version again costs $\epsilon$.

## 8. A marked-prime argument with no rational branch assumption

For a fixed degree-$d$ pencil over $\mathbf Q$ as in §5 with full group $S_d$, the bound $X^{2/M}/(\log X)^2$ holds whether or not a branch value is rational. In the rational case use §3 after a fractional linear transformation. Otherwise send a branch value $\beta$ to a finite coordinate and choose one ramified point over it. Work at primes $p\in[H^2,2H^2]$ splitting completely in a fixed normal field of definition of the marked data, outside bad reductions. Choose the resulting $p$-adic embedding. The lattice
$$
 \Lambda_p=\{(a,b)\in\mathbf Z^2:a-b\beta\equiv0\bmod p\}
$$
has determinant $p$. The denominator-cleared norm of $a-b\beta$ is a fixed binary form with no nonzero rational zero.

There are $\gg H^2/\log H$ such primes. Primes with a nonzero vector of length $<cH/\sqrt{\log H}$ in their lattice number $O(c^2H^2/\log H)$ for fixed $c>0$ and large $H$. Each such vector supplies a nonzero integer of polynomial size divisible by $p$, hence only boundedly many possible primes. Choose $c$ small so a fixed positive fraction remains.

For a remaining prime take a shortest vector $v_1$ and complete it to a lattice basis $v_1,v_2$, reducing the component of $v_2$ parallel to $v_1$ to at most $|v_1|/2$. Since $|v_1|\ll\sqrt p$ by the elementary planar lattice bound and the perpendicular component is $p/|v_1|$, both lengths are $O(H\sqrt{\log H})$. The two linear forms $b$ and $(a-\beta b)/p$ on $\Lambda_p/p\Lambda_p$ are nonzero, by taking respectively $b=1$ with an appropriate $a$, and $(p,0)$. For $v_1+jv_2$ each therefore rules out at most one $j\in\{0,1,2\}$. Choose an allowed vector. It is primitive in the lattice, hence primitive in $\mathbf Z^2$ since $p\nmid b$ and all other prime divisors of a common factor could be cancelled in the lattice.

Now $a/b$ is of height $\ll H\sqrt{\log H}$ and has distance of valuation one from the marked branch at $p$. Every parameter occurs boundedly often by the same norm argument. Thin-set exceptions are negligible even at this enlarged height. Each surviving field has discriminant $\ll (H\sqrt{\log H})^M$, so contains only boundedly many of the marks among its ramified primes. Set $H$ equal to a sufficiently small multiple of $X^{1/M}/\sqrt{\log X}$. This proves the claim. This argument uses only the ordinary Chebotarev theorem for a **fixed** field and does not require a squarefree-values conjecture.

## 9. What the checks establish

[QuarticPlane.lean](../../formalization/distribution/ECPoints/QuarticPlane.lean) proves the factorization giving the three points, the equations excluding affine singularities, the transverse coefficient and its nonvanishing at infinity, and an explicit perturbation estimate for the Gram matrix. The induction from these coordinates to projective geometry and number-field counts above remains a paper argument. The reusable rank-growth construction is related to [Lemke Oliver and Thorne, Theorems 1.1 and 1.5](https://arxiv.org/pdf/1810.04018#page=2). Their prescribed-sign comparison, including a parity-based route to two ranks, should be kept distinct from constructing several trace-zero points in these symmetric fields. The results here do not assert a priority date or that the exponents are best possible.

## 10. A direct count for the formalized quartic family

**Paper deduction using a separate external input.** For $E_0:Y^2=X^3-X$, the [formalized family](../../formalization/distribution/README.md) gives a short way to test the $X^{1/4}$ case of §5. Take $m=1$, $A=-1$, $B=0$ in §2. The excluded slope expression is $-44$, so the plane curve is smooth of genus three. In the two abscissas its equation is

$$
 (x^2+xy+y^2+x-y-1)^2=4(x^3-x).
$$

Intersect it with $vy=ux-w$ for positive $u,v,w\le H$ that are all $1\bmod 715$. [QuarticPrimitive.lean](../../formalization/distribution/ECPoints/QuarticPrimitive.lean) and [QuarticGalois.lean](../../formalization/distribution/ECPoints/QuarticGalois.lean) together give an irreducible quartic intersection with full symmetric group and rank gain at least two for every such line. Here the coefficient of $x^4$ after clearing denominators is $(v^2+uv+u^2)^2\ne0$, so no point at infinity is missing.

Restrict to triples of greatest common divisor one. These represent distinct lines. Möbius inversion counts them as

$$
 \frac{H^3}{715^3}\prod_{\ell\text{ prime},\ \ell\nmid715}(1-\ell^{-3})+O(H^2).
$$

Indeed a common divisor $j$ must be coprime to 715. Each coordinate then has $H/(715j)+O(1)$ choices, and the accumulated error is $O(H^2)$ on summing up to $H$. The discriminant argument in §5 applies to this plane system with $d=4$ and $g=3$. It gives $|D_F|\ll H^{12}$ using the trace determinant of the incidence family. Bounding the discriminant of the chosen monic polynomial directly would needlessly inflate the power.

A point of degree four on this curve lies on at most one rational line, since two different rational lines intersect at a rational point. Each line whose field is isomorphic to a fixed $F$ therefore contributes a distinct point to $C(F)$ after choosing an embedding into $F$. The external uniform Mordell bound in §5 would bound this multiplicity independently of $F$. Taking $H$ a sufficiently small multiple of $X^{1/12}$ gives $\gg X^{1/4}$ distinct fields in this congruence family under that input. This deduction requires neither a generic-monodromy argument nor an exceptional-set estimate for independence. The multiplicity bound, geometry and discriminant estimate remain outside the local Lean proof.
