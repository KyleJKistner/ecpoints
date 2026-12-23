import MRField.Release.Selmer.Transport

/-!
# Leading terms under comparison of paired contractions

The input from excision consists of maps on cochains and preservation of
the residual pairing on cycles. Projecting the images of the two families
of representatives produces the comparison matrices. Duality determines
the second matrix modulo the ideal from agreement in degree one.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Excision

open Comparison Reduction Matrix

variable {E ι C₀ C₁ C₂ C₃ : Type*} [CommRing E]
  [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup C₃]
  [Module E C₀] [Module E C₁] [Module E C₂] [Module E C₃]
  {d : C₀ →ₗ[E] C₁} {δ : C₁ →ₗ[E] C₂} {g : C₂ →ₗ[E] C₃}
  {I : Ideal E} {t : E}

section Products

variable [StarRing E] (B : Cups δ)

/-- The degree (2,1) part of the skew projection on cochains. -/
def product (t : E) (y : C₂) (x : C₁) : E :=
  t * (B.P y x - star (B.Q x y))

/-- The residual cup homotopy identifies the projected value with the
ordinary traced product whenever both inputs represent residual cycles. -/
theorem product_mod [StarRing (E ⧸ I)] (R : ResidualCup I g B)
    (hs : ∀ s, Ideal.Quotient.mk I (star s) = star (Ideal.Quotient.mk I s))
    (ht : t + t = 1) {x : C₁} {y : C₂}
    (hx : δ x ∈ I • (⊤ : Submodule E C₂)) (hy : g y = 0) :
    Ideal.Quotient.mk I (product B t y x) = Ideal.Quotient.mk I (B.P y x) := by
  rw [product, map_mul, map_sub, hs, R.skew hx hy, star_neg, star_star,
    sub_neg_eq_add, mul_add, ← add_mul, ← map_add, ht, map_one, one_mul]

private lemma add_left (y z : C₂) (x : C₁) :
    product B t (y + z) x = product B t y x + product B t z x := by
  simp only [product, map_add, AddMonoidHom.add_apply, star_add, ← mul_add, add_sub_add_comm]

private lemma add_right (y : C₂) (x z : C₁) :
    product B t y (x + z) = product B t y x + product B t y z := by
  simp only [product, map_add, AddMonoidHom.add_apply, star_add, ← mul_add, add_sub_add_comm]

private lemma filtered (hs : ∀ r ∈ I, star r ∈ I) (y : C₂)
    {x : C₁} (hx : x ∈ I • (⊤ : Submodule E C₁)) : product B t y x ∈ I := by
  refine Submodule.smul_induction_on (p := fun z => product B t y z ∈ I) hx ?_ ?_
  · intro r hr z _
    rw [product, B.pR, B.qL, StarMul.star_mul, mul_comm (star (B.Q z y)), ← mul_sub]
    exact I.mul_mem_left _ (I.mul_mem_right _ (hs r hr))
  · intro u v hu hv
    rw [add_right]
    exact I.add_mem hu hv

/-- The middle chain identity kills a degree-two boundary against a
degree-one cochain closed only after reduction. -/
theorem boundary_left (hs : ∀ r ∈ I, star r ∈ I) (z : C₁)
    {x : C₁} (hx : δ x ∈ I • (⊤ : Submodule E C₂)) :
    product B t (δ z) x ∈ I := by
  rw [product, B.chain, ← B.chain x z]
  apply I.mul_mem_left
  refine Submodule.smul_induction_on
    (p := fun w => B.Q z w - star (B.P w z) ∈ I) hx ?_ ?_
  · intro r hr w _
    rw [B.qR, B.pL, StarMul.star_mul, mul_comm (star (B.P w z)), ← mul_sub]
    exact I.mul_mem_right _ (hs r hr)
  · intro u v hu hv
    rw [map_add, map_add, AddMonoidHom.add_apply, star_add, add_sub_add_comm]
    exact I.add_mem hu hv

private lemma replace_right (hs : ∀ r ∈ I, star r ∈ I)
    {y : C₂} (hy : g y = 0)
    (bd : ∀ w, g w = 0 → ∀ z, product B t w (d z) ∈ I)
    {a x : C₁} (ha : ∃ z, a - (x + d z) ∈ I • (⊤ : Submodule E C₁)) :
    Ideal.Quotient.mk I (product B t y a) = Ideal.Quotient.mk I (product B t y x) := by
  obtain ⟨z,hz⟩ := ha
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr (filtered (t := t) B hs y hz)
  conv_lhs => rw [← sub_add_cancel a (x + d z), add_right, add_right]
  rw [map_add, h, zero_add, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (bd y hy z), add_zero]

variable [Fintype ι] [DecidableEq ι] {M : Matrix ι ι E}
  (T : Contraction d δ g (action M))

/-- The block used in the dual basis condition of a paired model. -/
def block (t : E) : Matrix ι ι E :=
  let F := Frame.ofContraction T
  Pairing.projection t (F.A B) (F.Q B)

theorem read (dual : block B T t = 1) (v : ι → E) (j : ι) :
    product B t (T.i₂ v) ((Frame.ofContraction T).X j) = v j := by
  let F := Frame.ofContraction T
  have expand : v = ∑ i, v i • (Pi.single i 1 : ι → E) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h : ((F.Q B)ᴴ *ᵥ v) j = star (B.Q (F.X j) (T.i₂ v)) := by
    conv_rhs => rw [expand, map_sum, map_sum, star_sum]
    simp only [Matrix.mulVec, dotProduct, Frame.Q, Matrix.of_apply, Matrix.conjTranspose_apply,
      map_smul, B.qR, StarMul.star_mul, star_star]
    rfl
  have he : (block B T t *ᵥ v) j = v j := by rw [dual, Matrix.one_mulVec]
  change ((t • (F.A B - (F.Q B)ᴴ)) *ᵥ v) j = _ at he
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Pi.smul_apply, Pi.sub_apply,
    Frame.apply_unprojected, h] at he
  exact he

omit [DecidableEq ι] in
/-- On a closed cochain the second homotopy leaves just one boundary.
Its pairing vanishes residually, even for nonclosed integral lifts. -/
private theorem project_cycle (hs : ∀ r ∈ I, star r ∈ I)
    {y : C₂} (hy : g y = 0) {x : C₁} (hx : δ x ∈ I • (⊤ : Submodule E C₂)) :
    Ideal.Quotient.mk I (product B t y x) =
      Ideal.Quotient.mk I (product B t (T.i₂ (T.p₂ y)) x) := by
  have he : T.i₂ (T.p₂ y) + δ (T.s₂ y) + T.s₃ (g y) = y :=
    LinearMap.congr_fun T.homotopy₂ y
  rw [hy, map_zero, add_zero] at he
  conv_lhs => rw [← he, add_left, map_add]
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (boundary_left B hs _ hx), add_zero]

end Products

variable {C₀' C₁' C₂' C₃' : Type*}
  [AddCommGroup C₀'] [AddCommGroup C₁'] [AddCommGroup C₂'] [AddCommGroup C₃']
  [Module E C₀'] [Module E C₁'] [Module E C₂'] [Module E C₃']
  {d' : C₀' →ₗ[E] C₁'} {δ' : C₁' →ₗ[E] C₂'} {g' : C₂' →ₗ[E] C₃'}
  [Fintype ι] [DecidableEq ι] {M M' : Matrix ι ι E}
  (T : Contraction d δ g (action M)) (U : Contraction d' δ' g' (action M'))
  (f₁ : C₁ →ₗ[E] C₁') (f₂ : C₂ →ₗ[E] C₂')

/-- Project the images of the chosen degree-one representatives. -/
def P : Matrix ι ι E := Transport.coords U (fun i => f₁ ((Frame.ofContraction T).X i))

/-- Project the images of their degree-two duals. -/
def Q : Matrix ι ι E := Matrix.of fun j i => U.p₂ (f₂ ((Frame.ofContraction T).Y i)) j

theorem chain (comm : ∀ x, δ' (f₁ x) = f₂ (δ x)) :
    M' * P T U f₁ = Q T U f₂ * M := by
  let F := Frame.ofContraction T
  apply Matrix.ext
  intro j i
  have h : U.p₂ (δ' (f₁ (F.X i))) = M' *ᵥ U.p₁ (f₁ (F.X i)) :=
    LinearMap.congr_fun U.proj _
  change (M' *ᵥ U.p₁ (f₁ (F.X i))) j = _
  rw [← h, comm, F.columns, map_sum, map_sum, Matrix.mul_apply]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Q, Matrix.of_apply, mul_comm, F]

theorem P_id (align : Transport.Aligned U I (fun i => f₁ ((Frame.ofContraction T).X i))) :
    (P T U f₁).map (Ideal.Quotient.mk I) = 1 :=
  Transport.coords_id U align

variable [StarRing E] {B : Cups δ} {B' : Cups δ'}

/-- The dual basis identities concern the two separate contractions.
All compatibility conditions on the comparison concern actual cochains. -/
structure Compatible (I : Ideal E) (t : E) (B : Cups δ) (B' : Cups δ') : Prop where
  stable : ∀ r ∈ I, star r ∈ I
  dual : block B T t = 1
  dual' : block B' U t = 1
  comm : ∀ x, δ' (f₁ x) = f₂ (δ x)
  cycles : ∀ y, g y = 0 → g' (f₂ y) = 0
  align : Transport.Aligned U I (fun i => f₁ ((Frame.ofContraction T).X i))
  isometry : ∀ x y, δ x ∈ I • (⊤ : Submodule E C₂) → g y = 0 →
    Ideal.Quotient.mk I (product B' t (f₂ y) (f₁ x)) = Ideal.Quotient.mk I (product B t y x)
  boundary : ∀ y, g' y = 0 → ∀ z, product B' t y (d' z) ∈ I

variable {T U f₁ f₂}

/-- Given the two residual cup homotopies, it suffices to compare the
original traced products and test boundaries against the original cup. -/
theorem Compatible.of_unprojected [StarRing (E ⧸ I)]
    (R : ResidualCup I g B) (R' : ResidualCup I g' B')
    (hs : ∀ s, Ideal.Quotient.mk I (star s) = star (Ideal.Quotient.mk I s))
    (ht : t + t = 1) (dual : block B T t = 1) (dual' : block B' U t = 1)
    (comm : ∀ x, δ' (f₁ x) = f₂ (δ x)) (cycles : ∀ y, g y = 0 → g' (f₂ y) = 0)
    (align : Transport.Aligned U I (fun i => f₁ ((Frame.ofContraction T).X i)))
    (iso : ∀ x y, δ x ∈ I • (⊤ : Submodule E C₂) → g y = 0 →
      Ideal.Quotient.mk I (B'.P (f₂ y) (f₁ x)) = Ideal.Quotient.mk I (B.P y x))
    (bd : ∀ y, g' y = 0 → ∀ z, B'.P y (d' z) ∈ I) :
    Compatible T U f₁ f₂ I t B B' := by
  refine ⟨?_, dual, dual', comm, cycles, align, ?_, ?_⟩
  · intro r hr
    rw [← Ideal.Quotient.eq_zero_iff_mem, hs, Ideal.Quotient.eq_zero_iff_mem.mpr hr, star_zero]
  · intro x y hx hy
    have hx' : δ' (f₁ x) ∈ I • (⊤ : Submodule E C₂') := by
      rw [comm]
      exact map_filtration f₂ hx
    rw [product_mod B' R' hs ht hx' (cycles y hy), product_mod B R hs ht hx hy, iso x y hx hy]
  · intro y hy z
    have hz : δ' (d' z) ∈ I • (⊤ : Submodule E C₂') := by
      rw [show δ' (d' z) = 0 from LinearMap.congr_fun U.d₁d₀ z]
      exact Submodule.zero_mem _
    rw [← Ideal.Quotient.eq_zero_iff_mem, product_mod B' R' hs ht hz hy]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (bd y hy z)

/-- First project the closed image of a degree-two generator. Pairing
against the image of a degree-one generator makes the homotopy term
disappear. Only then replace the latter by its aligned representative.
This avoids a separate minimality hypothesis on the target. -/
theorem Compatible.Q_id (h : Compatible T U f₁ f₂ I t B B')
    (hm : M.map (Ideal.Quotient.mk I) = 0) :
    (Q T U f₂).map (Ideal.Quotient.mk I) = 1 := by
  apply Matrix.ext
  intro j i
  let F := Frame.ofContraction T
  let G := Frame.ofContraction U
  let y := f₂ (F.Y i)
  have hx := F.residual_cycle hm j
  have hy : g (F.Y i) = 0 := LinearMap.congr_fun T.incl_top (Pi.single i 1)
  have hx' : δ' (f₁ (F.X j)) ∈ I • (⊤ : Submodule E C₂') := by
    rw [h.comm]
    exact map_filtration f₂ hx
  have hy' : g' y = 0 := h.cycles _ hy
  have hp : g' (U.i₂ (U.p₂ y)) = 0 := LinearMap.congr_fun U.incl_top _
  have e := h.isometry _ _ hx hy
  change Ideal.Quotient.mk I (product B' t y (f₁ (F.X j))) =
      Ideal.Quotient.mk I (product B t (T.i₂ (Pi.single i 1)) (F.X j)) at e
  rw [project_cycle B' U h.stable hy' hx',
    replace_right B' h.stable hp h.boundary (x := G.X j) (h.align j),
    read B' U h.dual', read B T h.dual] at e
  change Ideal.Quotient.mk I (U.p₂ y j) = _
  simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using e

theorem Compatible.comparison (h : Compatible T U f₁ f₂ I t B B')
    (hm : M.map (Ideal.Quotient.mk I) = 0) :
    M' * P T U f₁ = Q T U f₂ * M ∧
    (P T U f₁).map (Ideal.Quotient.mk I) = 1 ∧ (Q T U f₂).map (Ideal.Quotient.mk I) = 1 :=
  ⟨chain T U f₁ f₂ h.comm, P_id T U f₁ h.align, h.Q_id hm⟩

/-- At any positive order the source bound suffices. Neither an order
bound on the target nor nilpotence of the coefficient ideal is required. -/
theorem Compatible.leading_eq (h : Compatible T U f₁ f₂ I t B B')
    {n : ℕ} (hn : 0 < n) (hm : M.map (Ideal.Quotient.mk (I ^ n)) = 0) :
    M'.map (Ideal.Quotient.mk (I ^ (n + 1))) = M.map (Ideal.Quotient.mk (I ^ (n + 1))) := by
  have hmin : M.map (Ideal.Quotient.mk I) = 0 :=
    Normalize.zero_mod_iff.mpr fun i j =>
      Ideal.pow_le_self hn.ne' (Normalize.zero_mod_iff.mp hm i j)
  obtain ⟨hc,hp,hq⟩ := h.comparison hmin
  exact Normalize.leading_eq hc hp hq hm

end Selmer.Excision

#print axioms Selmer.Excision.boundary_left
#print axioms Selmer.Excision.read
#print axioms Selmer.Excision.chain
#print axioms Selmer.Excision.Compatible.of_unprojected
#print axioms Selmer.Excision.Compatible.comparison
#print axioms Selmer.Excision.Compatible.leading_eq
