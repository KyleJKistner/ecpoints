import Selmer.EquationSix

/-!
# First variation with a nonzero old differential

In the two-term model the two old cohomology groups are the kernel and
cokernel of D. We compute the connecting homomorphism on these modules,
including its naturality under comparisons. For a pair of cycle columns we
identify the resulting class with a divided differential on the cochains,
and read the skew-projected and unprojected pairings of (A.6).
-/
set_option autoImplicit false
noncomputable section

namespace Selmer.Variation
open DualNumber TrivSqZeroExt Matrix Comparison Normalize
open scoped Selmer.Pairing

variable {R ι : Type*} [CommRing R] [Fintype ι] {D B : Matrix ι ι R}

abbrev H₁ (D : Matrix ι ι R) := LinearMap.ker (differential D)

/-- The old degree-two class of a vector. -/
def classOf (D : Matrix ι ι R) : (ι → R) →ₗ[R] Coker D :=
  (LinearMap.range (differential D)).mkQ

/-- The connecting homomorphism for D + ε B. -/
def beta (D B : Matrix ι ι R) : H₁ D →ₗ[R] Coker D :=
  classOf D ∘ₗ differential B ∘ₗ (LinearMap.ker (differential D)).subtype

lemma divided_iff (x z : ι → R[ε]) :
    Pairing.deform D B *ᵥ x = (ε : R[ε]) • z ↔
      D *ᵥ (fst ∘ x) = 0 ∧ D *ᵥ (snd ∘ x) + B *ᵥ (fst ∘ x) = fst ∘ z := by
  constructor
  · intro h
    constructor
    · funext i
      simpa [mulVec, dotProduct, fst_sum] using congrArg fst (congrFun h i)
    · funext i
      simpa [mulVec, dotProduct, snd_sum, DualNumber.snd_mul, Finset.sum_add_distrib]
        using congrArg snd (congrFun h i)
  · rintro ⟨hx,hz⟩
    funext i
    apply TrivSqZeroExt.ext
    · simpa [mulVec, dotProduct, fst_sum] using congrFun hx i
    · simpa [mulVec, dotProduct, snd_sum, DualNumber.snd_mul, Finset.sum_add_distrib]
        using congrFun hz i

/-- Every lift of an old cycle admits a divided differential. Its reduction
represents the same cokernel class, even when D has nonzero columns. -/
theorem beta_lift (x : H₁ D) (a : ι → R[ε]) (ha : fst ∘ a = x.val) :
    (∃ z, Pairing.deform D B *ᵥ a = (ε : R[ε]) • z) ∧
    ∀ z, Pairing.deform D B *ᵥ a = (ε : R[ε]) • z →
      classOf D (fst ∘ z) = beta D B x := by
  constructor
  · refine ⟨fun i => inl ((D *ᵥ (snd ∘ a) + B *ᵥ x.val) i), (divided_iff _ _).mpr ?_⟩
    rw [ha]
    exact ⟨x.property,rfl⟩
  · intro z hz
    have h := ((divided_iff _ _).mp hz).2
    rw [ha] at h
    apply (Submodule.Quotient.eq (LinearMap.range (differential D))).mpr
    exact ⟨snd ∘ a, eq_sub_iff_add_eq.mpr h⟩

section Naturality

variable {D' B' F G : Matrix ι ι R}

def onKernel (h : D' * F = G * D) : H₁ D →ₗ[R] H₁ D' :=
  ((differential F).comp (LinearMap.ker (differential D)).subtype).codRestrict _ (by
    intro x
    change D' *ᵥ F *ᵥ x.val = 0
    rw [mulVec_mulVec, h, ← mulVec_mulVec, show D *ᵥ x.val = 0 from x.property, mulVec_zero])

def onCoker (h : D' * F = G * D) : Coker D →ₗ[R] Coker D' :=
  Submodule.mapQ _ _ (differential G) (by
    rintro _ ⟨x,rfl⟩
    refine ⟨F *ᵥ x, ?_⟩
    change D' *ᵥ F *ᵥ x = G *ᵥ D *ᵥ x
    rw [mulVec_mulVec, h, mulVec_mulVec])

/-- A comparison need only be a chain map. Its two ε-coefficients may
be arbitrary, and only the reductions act on the end terms. -/
theorem beta_natural {F₁ G₁ : Matrix ι ι R}
    (h : Pairing.deform D' B' * Pairing.deform F F₁ =
      Pairing.deform G G₁ * Pairing.deform D B) :
    ∃ h₀ : D' * F = G * D,
      beta D' B' ∘ₗ onKernel h₀ = onCoker h₀ ∘ₗ beta D B := by
  rw [Pairing.deform_mul, Pairing.deform_mul, Pairing.deform_inj] at h
  refine ⟨h.1, ?_⟩
  apply LinearMap.ext
  intro x
  symm
  apply (Submodule.Quotient.eq (LinearMap.range (differential D'))).mpr
  refine ⟨F₁ *ᵥ x.val, eq_sub_iff_add_eq.mpr ?_⟩
  change D' *ᵥ F₁ *ᵥ x.val + B' *ᵥ F *ᵥ x.val = G *ᵥ B *ᵥ x.val
  rw [mulVec_mulVec, mulVec_mulVec, ← add_mulVec, h.2, add_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, show D *ᵥ x.val = 0 from x.property,
    mulVec_zero, add_zero]

end Naturality

section Pairings

variable [StarRing R] {A A₁ Q Q₁ : Matrix ι ι R}

private theorem kills (y : H₁ D) (z : ι → R) :
    star y.val ⬝ᵥ Dᴴ *ᵥ z = 0 := by
  rw [dotProduct_mulVec, ← star_mulVec, show D *ᵥ y.val = 0 from y.property,
    star_zero, zero_dotProduct]

/-- The left block of the old pairing, descended to the actual cokernel
by the chain identity and the cycle condition on the second variable. -/
def pair (h : A * D = Dᴴ * Q) (y : H₁ D) : Coker D →ₗ[R] R :=
  let f : (ι → R) →ₗ[R] R :=
    { toFun := fun z => star y.val ⬝ᵥ A *ᵥ z
      map_add' := by intros; rw [mulVec_add, dotProduct_add]
      map_smul' := by intros; rw [mulVec_smul, dotProduct_smul]; rfl }
  (LinearMap.range (differential D)).liftQ f (by
    rintro _ ⟨u,rfl⟩
    change star y.val ⬝ᵥ A *ᵥ D *ᵥ u = 0
    rw [mulVec_mulVec, h, ← mulVec_mulVec, kills])

lemma adjoint (h : A * D = Dᴴ * Q) : Qᴴ * D = Dᴴ * Aᴴ := by
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose h.symm

/-- (A.4) on old cohomology, in degrees two and one. -/
def projected (t : R) (h : A * D = Dᴴ * Q) (y : H₁ D) : Coker D →ₗ[R] R :=
  t • (pair h y - pair (adjoint h) y)

lemma projected_apply (t : R) (h : A * D = Dᴴ * Q) (y : H₁ D) (z : ι → R) :
    projected t h y (classOf D z) = star y.val ⬝ᵥ Pairing.projection t A Q *ᵥ z := by
  rw [Pairing.projection, smul_mulVec_assoc, dotProduct_smul, sub_mulVec, dotProduct_sub]
  rfl

/-- The infinitesimal chain identity, tested on two arbitrary old cycles.
The minus sign comes from the involution on ε. -/
theorem flip_beta
    (chain : Pairing.deform A A₁ * Pairing.deform D B =
      (Pairing.deform D B)ᴴ * Pairing.deform Q Q₁)
    (x y : H₁ D) :
    let h := (Pairing.chain_coefficients chain).1
    pair (adjoint h) y (beta D B x) = -star (pair h x (beta D B y)) := by
  have e := congrArg (fun M => star x.val ⬝ᵥ M *ᵥ y.val)
    (Pairing.chain_coefficients chain).2
  dsimp only at e
  simp only [add_mulVec, ← mulVec_mulVec, show D *ᵥ y.val = 0 from y.property,
    mulVec_zero, add_zero, dotProduct_add, kills, zero_add, neg_mulVec, dotProduct_neg] at e
  change star y.val ⬝ᵥ Qᴴ *ᵥ B *ᵥ x.val = -star (star x.val ⬝ᵥ A *ᵥ B *ᵥ y.val)
  rw [e, star_neg, neg_neg, dotProduct_mulVec, ← star_mulVec, star_dotProduct,
    dotProduct_mulVec _ Bᴴ, ← star_mulVec]

/-- (A.6) for arbitrary cycles, without requiring that they extend to a
basis. Only the old projected block needs to be in dual coordinates. -/
theorem read_cycles [DecidableEq ι] (t : R)
    (chain : Pairing.deform A A₁ * Pairing.deform D B =
      (Pairing.deform D B)ᴴ * Pairing.deform Q Q₁)
    (dual : Pairing.projection t A Q = 1) (x y : H₁ D) :
    let h := (Pairing.chain_coefficients chain).1
    star y.val ⬝ᵥ B *ᵥ x.val = projected t h y (beta D B x) ∧
      projected t h y (beta D B x) =
        t * (pair h y (beta D B x) + star (pair h x (beta D B y))) := by
  let h := (Pairing.chain_coefficients chain).1
  constructor
  · change _ = projected t h y (classOf D (B *ᵥ x.val))
    rw [projected_apply, dual, one_mulVec]
  · change t * (pair h y (beta D B x) - pair (adjoint h) y (beta D B x)) = _
    rw [flip_beta chain, sub_neg_eq_add]

end Pairings

section Columns

variable [DecidableEq ι] {i j : ι}

def basisCycle (hi : Pairing.Cycle D i) : H₁ D :=
  ⟨Pi.single i 1, by
    change D *ᵥ Pi.single i 1 = 0
    rw [mulVec_single_one]
    exact funext hi⟩

variable [StarRing R]

private theorem test_column (B : Matrix ι ι R) (hi : Pairing.Cycle D i)
    (hj : Pairing.Cycle D j) :
    star (basisCycle hj).val ⬝ᵥ B *ᵥ (basisCycle hi).val = B j i := by
  have e : star (Pi.single j 1 : ι → R) = Pi.single j 1 := by
    funext k
    by_cases h : k = j <;> simp [Pi.single_apply,h]
  change star (Pi.single j 1 : ι → R) ⬝ᵥ B *ᵥ Pi.single i 1 = _
  rw [e, single_one_dotProduct, mulVec_single_one, transpose_apply]

variable {C₀ C₁ C₂ C₃ : Type*}
  [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup C₃]
  [Module R[ε] C₀] [Module R[ε] C₁] [Module R[ε] C₂] [Module R[ε] C₃]
  {d₀ : C₀ →ₗ[R[ε]] C₁} {δ : C₁ →ₗ[R[ε]] C₂} {d₂ : C₂ →ₗ[R[ε]] C₃}
  {N : Matrix ι ι R[ε]} {a b : C₁} {z w : C₂}

variable (F : Frame δ N) (C : Cups δ)

omit [DecidableEq ι] in
lemma frame_chain :
    Pairing.deform ((F.A C).map fst) ((F.A C).map snd) *
      Pairing.deform (N.map fst) (N.map snd) =
    (Pairing.deform (N.map fst) (N.map snd))ᴴ *
      Pairing.deform ((F.Q C).map fst) ((F.Q C).map snd) :=
  F.chain C

/-- Compute the unprojected product on cohomology using arbitrary
cochain lifts in the two specified old classes. -/
theorem pair_cochains (zero : δ ∘ₗ d₀ = 0)
    (hi : Pairing.Cycle (N.map fst) i) (hj : Pairing.Cycle (N.map fst) j)
    (ha : Same d₀ (F.X i) a) (hb : Same d₀ (F.X j) b)
    (hz : δ a = (ε : R[ε]) • z) :
    pair (Pairing.chain_coefficients (frame_chain F C)).1 (basisCycle hj)
      (beta (N.map fst) (N.map snd) (basisCycle hi)) = (C.P z b).fst := by
  change star (basisCycle hj).val ⬝ᵥ (F.A C).map fst *ᵥ N.map snd *ᵥ (basisCycle hi).val = _
  rw [mulVec_mulVec, test_column]
  have e := same_product C zero ha hb (F.closed hi) (F.closed hj)
  rw [hz, C.pL, ← F.left_entry] at e
  have prod : F.A C * N = Pairing.deform ((F.A C).map fst * N.map fst)
      ((F.A C).map fst * N.map snd + (F.A C).map snd * N.map fst) :=
    Pairing.deform_mul _ _ _ _
  rw [prod] at e
  simpa [DualNumber.snd_mul, hi.right] using congrArg snd e.symm

omit [DecidableEq ι] [Fintype ι] in
theorem chain_divided (hz : δ a = (ε : R[ε]) • z) (hw : δ b = (ε : R[ε]) • w) :
    (C.Q b z).fst = -(C.P w a).fst := by
  have e := C.chain b a
  rw [hz, hw, C.pL, C.qR, Pairing.star_eps] at e
  simpa [DualNumber.snd_mul] using congrArg (fun v => -v.snd) e.symm

/-- Both equalities of (A.6). No cycle condition is imposed on any other
column. The half enters only as the scalar in the duality normalization. -/
theorem read_columns (t : R) (zero : δ ∘ₗ d₀ = 0)
    (dual : Pairing.projection t ((F.A C).map fst) ((F.Q C).map fst) = 1)
    (hi : Pairing.Cycle (N.map fst) i) (hj : Pairing.Cycle (N.map fst) j)
    (ha : Same d₀ (F.X i) a) (hb : Same d₀ (F.X j) b)
    (hz : δ a = (ε : R[ε]) • z) (hw : δ b = (ε : R[ε]) • w) :
    let skew := t * ((C.P z b).fst - star (C.Q b z).fst)
    (N j i).snd = skew ∧ skew = t * ((C.P z b).fst + star (C.P w a).fst) := by
  obtain ⟨h₁,h₂⟩ := read_cycles t (frame_chain F C) dual (basisCycle hi) (basisCycle hj)
  have h := h₁.trans h₂
  rw [test_column, pair_cochains F C zero hi hj ha hb hz,
    pair_cochains F C zero hj hi hb ha hw] at h
  dsimp only
  rw [chain_divided C hz hw, star_neg, sub_neg_eq_add]
  exact ⟨h,rfl⟩

variable (T : Reduction.Contraction d₀ δ d₂ (Reduction.action N))

omit [StarRing R] in
/-- Project an actual cochain lift through the contraction. The result
recovers both the old cycle and its connecting class. -/
theorem beta_cochain (ha : Same d₀ ((Frame.ofContraction T).X i) a)
    (hz : δ a = (ε : R[ε]) • z) :
    ∃ hi : Pairing.Cycle (N.map fst) i,
      classOf (N.map fst) (fst ∘ T.p₂ z) =
        beta (N.map fst) (N.map snd) (basisCycle hi) := by
  have hx : fst ∘ T.p₁ a = Pi.single i 1 := by
    obtain ⟨v,u,rfl⟩ := ha
    have e : T.p₁ ((Frame.ofContraction T).X i) = Pi.single i 1 :=
      LinearMap.congr_fun T.retract₁ _
    rw [map_add, map_add, e, show T.p₁ (d₀ v) = 0 from LinearMap.congr_fun T.proj_bot _,
      add_zero, map_smul]
    funext j
    by_cases h : j = i <;> simp [Pi.single_apply,h]
  have hd : Pairing.deform (N.map fst) (N.map snd) *ᵥ T.p₁ a = (ε : R[ε]) • T.p₂ z := by
    change N *ᵥ T.p₁ a = _
    rw [show N *ᵥ T.p₁ a = T.p₂ (δ a) from LinearMap.congr_fun T.proj.symm _, hz, map_smul]
  have h0 := ((divided_iff _ _).mp hd).1
  rw [hx, mulVec_single_one] at h0
  have hi : Pairing.Cycle (N.map fst) i := fun j => congrFun h0 j
  exact ⟨hi, (beta_lift (B := N.map snd) (basisCycle hi) _ hx).2 _ hd⟩

end Columns

section Frobenius

open Frobenius Boundary EquationSix OldPrimes

variable [StarRing R] [DecidableEq ι]
  {C₀ C₁ C₂ C₃ : Type*}
  [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup C₃]
  [Module R[ε] C₀] [Module R[ε] C₁] [Module R[ε] C₂] [Module R[ε] C₃]
  {d₀ : C₀ →ₗ[R[ε]] C₁} {δ : C₁ →ₗ[R[ε]] C₂} {d₂ : C₂ →ₗ[R[ε]] C₃}
  {N : Matrix ι ι R[ε]} {C : Cups δ}
  {W Γ κ S U : Type*} [AddCommGroup W] [Module R W] [Group Γ]
  {f : Translation.Form R W} {A : Sites Γ S} {c : Cochain f Γ κ}
  {d : Direction Γ R} {tr : A.Top R →ₗ[R] R}
  [DecidableEq S] [Fintype S] {old : Finset S} {k : R}

/-- Equation (6) at a selected pair of columns in the old dual bases.
The cochains have their own index type κ. It can index only the chosen
classes, independently of the size and other columns of the model. -/
theorem equation_six
    (T : Reduction.Contraction d₀ δ d₂ (Reduction.action N))
    (J : Realization A c d C tr U) (p : κ → U) (u : S → κ → W)
    (K : Kummer A c.χ old) {t : R} (half : t + t = 1)
    (dual : Pairing.projection t (((Frame.ofContraction T).A C).map fst)
      (((Frame.ofContraction T).Q C).map fst) = 1)
    (hc : J.Cycles p (OldPrimes.extend A c u))
    {i j : ι} {x y : κ}
    (ha : Same d₀ ((Frame.ofContraction T).X i) (J.lift p (OldPrimes.extend A c u) x))
    (hb : Same d₀ ((Frame.ofContraction T).X j) (J.lift p (OldPrimes.extend A c u) y))
    (ho : OldData A old c u)
    (marks : ∀ v, v = A.q₀ ∨ v = A.q₁ → c.Silent (A.σ v) ∧ K.unramified c v)
    (test : ∀ v, v ∈ old ∨ v = A.q₀ ∨ v = A.q₁ → A.generatorTest c d tr k v)
    (fixed : ∀ v, v ∉ old → v ≠ A.q₀ → v ≠ A.q₁ → ∀ g, d.ψ (A.loc v g) = 0)
    (kills : ∀ a, tr (A.compact c.χ a) = 0) (real : star k = k) :
    let b := K.prepare c u half
    Pairing.Cycle (N.map fst) i ∧ Pairing.Cycle (N.map fst) j ∧
      (N j i).snd = k * (b.value (A.σ A.q₁) x y - b.value (A.σ A.q₀) x y) := by
  let b := K.prepare c u half
  have symm : b.Symmetric := (K.simultaneous c u half ho).2.2.2.1
  have herm (v : S) (hv : v = A.q₀ ∨ v = A.q₁) :
      star (b.value (A.σ v) y x) = b.value (A.σ v) x y :=
    congrArg (fun m => m x y) (b.value_hermitian symm (marks v hv).1)
  have value (r s : κ) :
      (C.P (J.two (Realization.variation A c d (OldPrimes.extend A c u) r))
        (J.lift p (OldPrimes.extend A c u) s)).fst =
        k * (b.value (A.σ A.q₁) r s - b.value (A.σ A.q₀) r s) := by
    have e := (J.read_cup p _ hc r s).trans (K.evaluate c u half ho marks test fixed kills r s)
    rw [J.lift_d p _ hc, C.pL, DualNumber.snd_mul, fst_eps, zero_mul,
      snd_eps, one_mul, zero_add] at e
    exact e
  obtain ⟨hi,_⟩ := beta_cochain T ha (J.lift_d p _ hc x)
  obtain ⟨hj,_⟩ := beta_cochain T hb (J.lift_d p _ hc y)
  refine ⟨hi,hj,?_⟩
  obtain ⟨h₁,h₂⟩ := read_columns (Frame.ofContraction T) C t T.d₁d₀ dual hi hj ha hb
    (J.lift_d p _ hc x) (J.lift_d p _ hc y)
  rw [h₁.trans h₂, value, value, StarMul.star_mul, star_sub, real,
    herm A.q₁ (Or.inr rfl), herm A.q₀ (Or.inl rfl)]
  rw [mul_comm _ k, ← add_mul, ← mul_assoc, mul_add, ← add_mul, half, one_mul]

end Frobenius

end Selmer.Variation

#print axioms Selmer.Variation.beta_lift
#print axioms Selmer.Variation.beta_natural
#print axioms Selmer.Variation.read_cycles
#print axioms Selmer.Variation.pair_cochains
#print axioms Selmer.Variation.read_columns
#print axioms Selmer.Variation.beta_cochain
#print axioms Selmer.Variation.equation_six
