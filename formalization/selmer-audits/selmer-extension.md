# A sharper balance test for nonabelian projections

**Finite result and conditional application.** See [the scope and checks](README.md). The article’s weighted Hall criterion is sufficient. For a rank-two alternating projection one can retain a negative term discarded by the Hall argument. This admits an infinite family outside that criterion. At order $p^7$ the original criterion itself already covers every group under discussion except one isomorphism type. The proofs below concern the finite argument. Inferring a density theorem still requires the arithmetic, counting, conditional sampling and lifting steps in the dossier.

The reference is the [nonabelian dossier](../../text/extensions/Nonabelian_Dossier.txt), Part I §§1, 3–4 and Part II §§1, 3–5, particularly pp. 16–19. Its proposed application is to a fixed odd prime $p$, a fixed $E/\mathbf Q$ with surjective mod-$p$ representation and uniformly counted $G$-Galois fields by absolute discriminant, for fixed finite nonabelian class-two $G$ of exponent $p$.

## 1. A relaxation with a proof in Lean

Fix the commutator map $\beta:A\times A\to C$, where $C=[G,G]$, $A=G/C$ are $\mathbf F_p$-spaces. For $\tau\in C^\vee$ with $\operatorname{rank}(\tau\beta)=2$, put $B=\operatorname{rad}(\tau\beta)$, $P=A/B$ and $\rho:A\to P$. For each line $L\subset P$ use the actual weights of Part II

$$
N_L=|C|\sum_{\rho h\in L\setminus\{0\}} p^{-r(h)},\qquad
r(h)=\dim\beta(h,A),\qquad S_L=\sum_{M\ne L} N_M.
$$

Put $z=(p-1)/p^2$, $\gamma_1=1/p$, $\gamma_2=1/(p(p^2-1))$ and $m=(p-1)/2$. With $D=\mathbf F_p[u]/u^p$ and any multiplicity $g$, write $A_L$ for $a u+(b/2)\partial_u$ for a chosen $(a,b)\in L\setminus\{0\}$ acting diagonally on $D^g$. Write $K_L=\ker A_L$ and $I_L=\operatorname{im} A_L$. For $J\le D^g$ define

$$
t_L=\dim(J\cap K_L)-\dim\operatorname{im}(J\to D^g/I_L),\qquad
c_L=\operatorname{codim}_J\{x\in J:A_L^2x\in J\}.
$$

Part II, Lemma 3.1 gives a central mass of $zN_L$ for the corresponding nonzero Frobenius direction. Its width-one contribution is $-c_L$. The other contributions are $w t_L$ at projected noncentral inertia of width $w$, and $2t_L$ at central inertia of width two with this direction. Thus the proposed limiting excess per $\log\log Y$, multiplied by the **positive** factor $(p-1)p^3(p^2-1)$, is

$$
\mathcal E(J)=\sum_L N_L(a_0t_L-b_0c_L),\qquad
a_0=p^2(p^2+1)+2(p-1),\quad b_0=(p-1)(p^2-1).
$$

Indeed $a_0=p^3(p^2-1)(\gamma_1+2\gamma_2(1+z))$ and $b_0=p^3(p^2-1)\gamma_1 z$. There are no extra field-frequency or projective factors in their ratio.

**Proposition.** If for every $L$

$$
\frac{N_L}{S_L}<1+\frac{b_0}{m a_0}
=1+\frac{2(p^2-1)}{p^2(p^2+1)+2(p-1)}, \tag{R}
$$

then $\mathcal E(J)<0$ for every $J$ moved out of itself by some square. In particular it suffices that $N_L/S_L\le 1+(p-1)/p^4$ for every $L$. The old balance test required $N_L/S_L\le 1$.

**Proof.** For $M\ne L$ the commutator of $X=A_L$ and $Y=A_M$ is a nonzero scalar $c$ and $X^p=Y^p=0$. These are the operators of Part I, Lemma 2.1. The commutator follows by differentiating $u$. Nilpotence also follows directly. For $b=0$ multiplication by $u$ is nilpotent. Otherwise $\partial_u+\lambda u$ is conjugate to $\partial_u$ by multiplication by the truncated exponential $\sum_{j=0}^{(p-1)/2}(\lambda u^2/2)^j/j!$, whose derivative is $\lambda u$ times that polynomial modulo $u^p$. For $x\in\ker X$ one has $X^nY^nx=n!c^nx$ up through $n=p-1$. Consequently $K_L\to D^g/I_M$ is injective, and $Y^{p-1}$ induces an injection $K_L\to D^g/I_L$. In the first case apply $Y^{p-1}$ to a putative element of $I_M$, and in the second apply $X^{p-1}$ to the putative image in $I_L$.

These injections imply

$$
t_L+t_M\le0,\qquad t_L\le m c_M. \tag{1}
$$

For the second bound let $f=Y^2$. Start with $J\cap K_L$. Requiring $f x,\ldots,f^m x$ to stay in $J$ loses at most $c_M$ dimensions per step. At each stage the previous iterate lies in $J$, and the new condition composes that iterate with $J\xrightarrow{f}D^g\to D^g/J$, a map of rank $c_M$. The survivors inject via $f^m$ modulo $I_L$ into the image of $J$.

If all $t_L\le0$, one strict loss suffices. Otherwise there is a unique positive $t_L$. Every other line contributes at most $-N_M(a_0+b_0/m)t_L$ by (1), while $L$ contributes at most $N_L a_0t_L$. Condition (R) gives strict negativity. For the displayed smaller threshold use $m a_0<p^4(p^2-1)$, whose positive difference is $(p-1)(2p(p^4-1)+p^2(p^2-1)+2)/2$. This proves the proposition.

**Exceptional spaces.** When every square preserves $J$, the square-generated algebra on $D$ is the full product of matrix algebras on the even and odd summands by Part I, Lemma 2.1. Hence $J=(D_0\otimes B_0)\oplus(D_1\otimes B_1)$ as in Part II. The local excess is zero separately on these spaces. Thus the strict gap used for the finite list in Part II §4 is retained. At each fixed multiplicity the list is finite, so a sufficiently small reserve of the prescribed width-one slots still preserves every strict inequality. This is exactly the use of balance there. For higher-rank projections the original separate test remains in force. The relaxation alone does not prove a product-closure statement for mixtures of projections of different ranks.

**Lean scope.** In [Defect.lean](../distribution/ECPoints/Defect.lean), namespace `ECPoints.Defect`, `codimension_bound` proves the orbit dimension estimate, `weighted_strict` the weighted implication, `transverse` the commutator step, and `negative_of_commutator` the combined strict criterion. `negative_of_small_imbalance` specializes to the displayed $a_0,b_0$, characteristic $p=2m+1\ge3$, and the bound $1+(p-1)/p^4$. Its hypotheses require positive rational weights, the weight bound, nilpotent operators with nonzero scalar commutator on distinct lines, and some square moving a vector of $J$ outside $J$. The coordinate realization, local formula, exceptional-space classification, and weight classifications in §§2–4 below are mathematical arguments outside that Lean theorem. The main Lean declaration compiled with warnings as errors in Lean 4.19.0. Its axiom report lists only propositional extensionality, classical choice and quotient soundness.

## 2. Computing all line weights from small linear maps

For a plane projection, put $C'=\ker\tau$, choose a linear section $s:P\to A$, and let $\gamma=\beta|_{B\times B}$, $\eta_v(u)=\beta(sv,u)$ for $u\in B$. Both have values in $C'$. For $\ell\in(C')^\vee$ put

$$
D_\ell=\operatorname{rad}(\ell\gamma),\qquad
\Phi_\ell:P\to D_\ell^\vee,\qquad
\Phi_\ell(v)=\ell\eta_v|_{D_\ell}.
$$

The map $\Phi_\ell$ does not depend on the section because $\ell\gamma$ kills $D_\ell$. For $0\ne v\in L$ the common normalization of $N_L$ is

$$
N_L=\frac{(p-1)|C|p|B|^2}{|A||C'|}
  \sum_{\ell\in(C')^\vee}
    p^{-\operatorname{rank}(\ell\gamma)}\,\mathbf1_{\Phi_\ell(v)=0}. \tag{2}
$$

To verify this, write $h=sv+t$, $t\in B$. Since $\ker\beta(h,-)$ projects to $L$ and contains $h$, its size equals $p$ times the number of $u\in B$ solving $\gamma(t,u)+\eta_v(u)=0$. Sum over $t,u$ by additive-character orthogonality on $C'$. For fixed $\ell$, the sum over $t$ vanishes unless $u\in D_\ell$, in which case it gives $|B|$. The remaining character sum over $D_\ell$ contributes its size precisely when $\Phi_\ell(v)=0$. All $p-1$ nonzero vectors on $L$ have the same contribution. This proves (2).

The zero functional contributes one to all lines after removing the common factor. Each **projective** nonzero $\ell$ contributes $(p-1)p^{-\operatorname{rank}(\ell\gamma)}$ to all lines, one line, or no line according as $\Phi_\ell$ has rank zero, one or two. This is a small exact check for any fixed bracket.

## 3. A classification when the commutator group has dimension three

Assume $\dim C=3$. Part I §1.2 already gives the original Hall condition in every projection of rank at least four, since $\dim C\le n+1$ for rank $2n\ge4$. In a plane $\dim C'=2$. Here the image of an alternating map means the span of its values. The only possible ratios $N_L/S_L>1$ are as follows.

| Image of $\gamma$ | When a line is too heavy | Ratio | Consequence |
|---|---|---|---|
| Zero | $\rho^{-1}L$ is abelian under the bracket | $p$ | Positive excess for $J=K_L$ |
| Dimension one | The unique projective $\ell_0$ killing $\gamma$ has $\ker\Phi_{\ell_0}=L$ and all other projective $\ell$ have the same kernel $L$ | $1+(p-1)p^{-r}$, where $r$ is the rank of the scalar form underlying $\gamma$ | Positive excess for $J=K_L$ if $r=2$. Condition (R) holds if $r\ge4$ |
| Dimension two | Impossible | At most one | Original criterion applies |

**Proof of the table.** If the image is two-dimensional, every nonzero scalar form has rank at least two. All the extra terms on a line sum to at most $(p+1)(p-1)/p^2<p-1$. The common unit term alone supplies mass $p$ on the other lines.

If $\gamma=0$, the map $\ell\mapsto\Phi_\ell$ is injective. Indeed $\beta(A,B)$ spans $C'$ because the bracket of the two section vectors supplies at most one further dimension in $C$. For a fixed $v\in L\setminus\{0\}$ the condition $\Phi_\ell(v)=0$ is a linear constraint on $\ell$. Unless $\eta_v=0$ it picks at most one projective functional, so that the weight is at most $p$. If $\eta_v=0$, the whole preimage of $L$ is abelian. Every nonzero projective functional contributes just on $L$. Its weight is $1+(p+1)(p-1)=p^2$ and the other $p$ lines have weight one each.

In the one-dimensional case, $\Phi_{\ell_0}$ cannot vanish identically, by the spanning argument applied to $C'/\operatorname{im}\gamma$. The other $p$ projective functionals have a common radical $D$ and scalar rank $r\ge2$. Their total possible contribution is at most $p(p-1)p^{-r}<p-1$. A heavy line therefore needs $\ker\Phi_{\ell_0}=L$. On that line all remaining projective functionals, represented by $\ell_1+t\ell_0$, have the same restriction to $D$ when evaluated at $v\in L$. Either none contributes there or all do. In the latter case let $q$ of the $p$ give identically zero maps. Setting $u=(p-1)p^{-r}$, the line has mass $p+pu$ while the other $p$ lines together have mass $p(1+qu)$. The ratio exceeds one precisely when $q=0$, giving the stated formula.

For $J=K_L$ in one copy, $t_L=1$, $c_L=0$, and $t_M=-1$, $c_M=1$ for $M\ne L$. This follows from the single block of length $p$ and transversality. In particular $A_M^2$ cannot preserve $K_L$ because $A_M^{p-1}$ injects it modulo $I_L$ while $K_L\subset I_L$. Thus $\mathcal E(K_L)=a_0(N_L-S_L)-b_0 S_L$. For $r=2$ the sign is positive since $a_0(p-1)/p^2-b_0=(p-1)(2+2(p-1)/p^2)>0$. The case of ratio $p$ is stronger still. By the logic of Part II §5 this would obstruct tightness for that restricted residual system if the cited arithmetic inputs hold. It gives no lower bound on the Mordell–Weil rank.

**Order $p^7$.** For larger commutator dimension the inequality $\dim C\le\binom{\dim A}{2}$ rules out order $p^7$. For smaller dimension Part I §1.2 applies. When $\dim C=3$ and $\dim A=4$ we have $\dim B=2$. A nonzero scalar alternating form there has trivial radical, so the second row cannot fail. In the first row the abelian hyperplane $H=\rho^{-1}L$ has dimension three. For $z\notin H$ the map $H\to C$, $x\mapsto\beta(z,x)$, must be surjective and hence bijective. Choosing coordinates produces exactly the bracket $\beta((a,y),(a',y'))=ay'-a'y$ with $y\in\mathbf F_p^3$ of Part II §5. Conversely that group fails. This proves the exact exception for the **group test**, without needing a classification of groups of order $p^7$.

## 4. An infinite family that uses the relaxation

For $d\ge1$ let $A$ have basis $h,z,s,t,x_1,y_1,\ldots,x_d,y_d$, and $C$ basis $a,b,c$. The nonzero brackets up to alternation are

$$
[h,z]=a,\qquad [z,s]=b,\qquad [z,t]=c,\qquad [x_i,y_i]=b.
$$

The half-bracket group has order $p^{7+2d}$. A nonzero $\tau$ with $\tau(b)\ne0$ has scalar rank $2d+2$ because its restriction to $h,z,s,t$ is a nonzero decomposable form and the symplectic part has rank $2d$. The higher-rank criterion therefore applies. When $\tau(b)=0$, the projection has rank two. Its radical $B$ contains all $x_i,y_i$, the vector $s$ and the kernel line of the nonzero functional $\tau\beta(z,-)$ on $\langle h,t\rangle$. The restricted bracket has image $\langle b\rangle$ and scalar rank $2d$. The line in $P$ coming from $\langle h,t\rangle$ pairs trivially with $B$. The other direction $z$ pairs with $s$ into $b$ and with the kernel line into an independent nonzero multiple of a vector in $\langle a,c\rangle$. Both vectors used for this test lie in the radical of the scalar restriction. Hence every nonzero projective $\ell$ has the same kernel line in (2).

Thus every plane has ratio $1+(p-1)p^{-2d}$. For $d\ge2$ every plane fails the original balance test but passes (R). In particular $p=3,d=2$ gives $83/81$ against threshold $55/47$. For $d=1$ the restricted excess is positive. There is also an example one order lower at $p^8$. Take $h,z,s,x,y$ and $[h,z]=a$, $[z,s]=[x,y]=b$, $[z,x]=c$. For $\tau=a^\vee$ the restricted scalar form has rank two and radical $\langle s\rangle$. The annihilator of $b$ detects $[z,x]$ and all other functionals detect $[z,s]$, giving the same obstruction.

## 5. Reproduction and novelty boundary

Run `python3 -B plane_weights.py` in [checks/selmer](../../checks/selmer) with assertions enabled. It enumerated all 33,880 three-dimensional spaces of alternating forms on $\mathbf F_3^4$ in fixed coordinates. Of 157,300 projective rank-two projections, 520 failed balance. The 40 failing spaces were exactly the 40 spaces of forms sharing a fixed linear factor. The script separately recomputed the line weights in the infinite family at $(p,d)=(3,1),(3,2),(3,3),(5,1),(5,2)$. The ratios were $11/9,83/81,731/729,29/25,629/625$. These finite checks corroborate the formulas. They do not test the density assertions.

The arguments above were derived from the supplied manuscript. The strengthened criterion, classification of heavy lines, and family are additions to that text. The proof uses elementary orbit dimensions and finite character orthogonality. The claim of an addition concerns the manuscript’s content only. No global priority claim is justified.
