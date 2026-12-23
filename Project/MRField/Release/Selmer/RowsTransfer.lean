import MRField.Release.Selmer.Transfer
import MRField.Release.Selmer.ExcisionMaps

/-!
# Comparing two presentations by a map on continuous cochains

Use the alignment of the original representatives, before contraction.
Both normalizations then supply the two dual blocks. The actual and
truncated degree-two kernels coincide, so no map between the auxiliary
tails is needed. Only the unprojected left cup need be compared.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Transfer

open Matrix Comparison Reduction

variable {E ι : Type*} [CommRing E] [StarRing E] [Fintype ι] [DecidableEq ι]
  {I : Ideal E} {t : E} {M N : Matrix ι ι E}
  {W X Y P : Type*} [AddCommGroup W] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup P]
  [Module E W] [Module E X] [Module E Y] [Module E P]
  {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module E (C i)]
  {d : W →ₗ[E] X} {δ : X →ₗ[E] Y} {g : Y →ₗ[E] C 0}
  {τ : ∀ i, C i →ₗ[E] C (i+1)} {j : P →ₗ[E] C 0}
  {h : (ι → E) →ₗ[E] X} {B : Cups δ} {T : Tail.Model d δ g τ j (action M)}
  {W' X' Y' P' : Type*} [AddCommGroup W'] [AddCommGroup X'] [AddCommGroup Y']
  [AddCommGroup P'] [Module E W'] [Module E X'] [Module E Y'] [Module E P']
  {C' : ℕ → Type*} [∀ i, AddCommGroup (C' i)] [∀ i, Module E (C' i)]
  {d' : W' →ₗ[E] X'} {δ' : X' →ₗ[E] Y'} {g' : Y' →ₗ[E] C' 0}
  {τ' : ∀ i, C' i →ₗ[E] C' (i+1)} {j' : P' →ₗ[E] C' 0}
  {h' : (ι → E) →ₗ[E] X'} {B' : Cups δ'} {U : Tail.Model d' δ' g' τ' j' (action N)}
  (src : Presentation.IsPresentation I t h B T)
  (dst : Presentation.IsPresentation I t h' B' U)
  (f₁ : X →ₗ[E] X') (f₂ : Y →ₗ[E] Y')
  (align : ∀ i, ∃ w, f₁ (h (Pi.single i 1)) - (h' (Pi.single i 1) + d' w) ∈
    I • (⊤ : Submodule E X'))

include src dst align in
theorem align_presentations :
    Transport.Aligned U.low I (fun i => f₁ ((Frame.ofContraction T.low).X i)) := by
  intro i
  obtain ⟨w,hw⟩ := align i
  have a := map_filtration f₁ (src.lifts (Pi.single i 1))
  rw [map_sub] at a
  have b := dst.lifts (Pi.single i 1)
  refine ⟨w,?_⟩
  change f₁ (T.low.i₁ (Pi.single i 1)) - _ ∈ _
  convert Submodule.add_mem _ (Submodule.sub_mem _ hw a) b using 1
  abel


variable (fix : ∀ r, Ideal.Quotient.mk I (star r) = Ideal.Quotient.mk I r)
  (comm : ∀ x, δ' (f₁ x) = f₂ (δ x))
  (cycles : ∀ y, g y = 0 → g' (f₂ y) = 0)
  (skew : ∀ x y, δ x ∈ I • (⊤ : Submodule E Y) → g y = 0 →
    Ideal.Quotient.mk I (B.Q x y) = -Ideal.Quotient.mk I (B.P y x))
  (skew' : ∀ x y, δ' x ∈ I • (⊤ : Submodule E Y') → g' y = 0 →
    Ideal.Quotient.mk I (B'.Q x y) = -Ideal.Quotient.mk I (B'.P y x))
  (bd : ∀ y, g' y = 0 → ∀ z, B'.P y (d' z) = 0)
  (iso : ∀ x y, δ x ∈ I • (⊤ : Submodule E Y) → g y = 0 →
    Ideal.Quotient.mk I (B'.P (f₂ y) (f₁ x)) = Ideal.Quotient.mk I (B.P y x))

include src dst align fix comm cycles skew skew' bd iso

/-- The sign of the right cup follows from the two signed transpose
identities on residual cycles. Both inputs of the isometry are the
unprojected left products. -/
theorem compatible_presentations :
    Excision.Compatible T.low U.low f₁ f₂ I t B B' := by
  have ker (y : Y) (hy : T.b y = 0) : g y = 0 := by
    rw [← LinearMap.mem_ker,T.ker_eq]
    exact hy
  have ker' (y : Y') : U.b y = 0 ↔ g' y = 0 := by
    rw [← LinearMap.mem_ker,← LinearMap.mem_ker,U.ker_eq]
  refine ⟨?_,src.dual.1,dst.dual.1,comm,?_,align_presentations src dst f₁ align,?_,?_⟩
  · intro r hr
    rw [← Ideal.Quotient.eq_zero_iff_mem, fix,Ideal.Quotient.eq_zero_iff_mem.mpr hr]
  · exact fun y hy => (ker' _).mpr (cycles y (ker y hy))
  · intro x y hx hy
    have hx' : δ' (f₁ x) ∈ I • (⊤ : Submodule E Y') := by
      rw [comm]
      exact map_filtration f₂ hx
    have hz := ker y hy
    simp only [Excision.product,map_mul,map_sub,fix,skew' _ _ hx' (cycles y hz),
      skew _ _ hx hz, iso x y hx hz]
  · intro y hy z
    have hz : δ' (d' z) ∈ I • (⊤ : Submodule E Y') := by
      rw [show δ' (d' z) = 0 from LinearMap.congr_fun U.low.d₁d₀ z]
      exact Submodule.zero_mem _
    have h := (ker' y).mp hy
    rw [← Ideal.Quotient.eq_zero_iff_mem,Excision.product,map_mul,map_sub,fix,
      skew' _ _ hz h,bd y h,map_zero,neg_zero,sub_zero,mul_zero]

/-- One comparison of the original cochain lifts gives an edge in the
zigzag of minimal paired presentations. -/
theorem of_presentations : Joined I M N :=
  arrow (compatible_presentations src dst f₁ f₂ align fix comm cycles skew skew' bd iso)
    src.minimal

end Selmer.Transfer

#print axioms Selmer.Transfer.of_presentations
