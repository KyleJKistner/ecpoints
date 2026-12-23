import MRField.Release.Selmer.RowsGlobal
import MRField.Release.Selmer.RowsArrow

/-!
# Aligning prescribed lifts by their ordinary global classes

Projecting a prescribed lift to its normalized contraction gives
closedness modulo the ideal. If the ordinary global residual classes
agree after pullback, the local H⁰ and H¹ comparisons produce an
actual degree-zero cochain aligning the two fibre representatives.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Transfer
open Matrix Reduction Comparison

variable {E ι : Type*} [CommRing E] [Fintype ι] [DecidableEq ι]
  {I : Ideal E} {t : E} {M : Matrix ι ι E}
  {W X Y P : Type*} [AddCommGroup W] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup P]
  [Module E W] [Module E X] [Module E Y] [Module E P]
  {C : ℕ → Type*} [∀ i, AddCommGroup (C i)] [∀ i, Module E (C i)]
  {d : W →ₗ[E] X} {δ : X →ₗ[E] Y} {g : Y →ₗ[E] C 0}
  {τ : ∀ i, C i →ₗ[E] C (i+1)} {j : P →ₗ[E] C 0}
  {h : (ι → E) →ₗ[E] X} {T : Tail.Model d δ g τ j (action M)}

theorem prescribed_closed [StarRing E] {B : Cups δ}
    (src : Presentation.IsPresentation I t h B T) (i : ι) :
    δ (h (Pi.single i 1)) ∈ I • (⊤ : Submodule E Y) := by
  have x := map_filtration δ (src.lifts (Pi.single i 1))
  rw [map_sub] at x
  have y : δ (T.low.i₁ (Pi.single i 1)) ∈ I • (⊤ : Submodule E Y) :=
    (Frame.ofContraction T.low).residual_cycle src.minimal i
  simpa only [sub_add_cancel] using Submodule.add_mem _ x y


open Filter Bar Boundary RawFibre Subcomplex ContinuousFibre ResidualRows

variable {k V Z Γ S : Type*} [Field k] [AddCommGroup V] [Module E V]
  [AddCommGroup Z] [Module k Z] [Group Γ]
  {L : Γ →* Module.End E V} {L₀ : Γ →* Module.End k Z}
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  (F : Diagram A L N O) (G : Diagram A L₀ N O)
  [Finite E] {p : V →+ Z} [I.IsMaximal] {n : ℕ}
  (nil : I ^ n = ⊥) (pos : ∀ v, (F.pos v).Terms)
  (ker : ∀ x, p x = 0 ↔ x ∈ I • (⊤ : Submodule E V))
  (act : ∀ g x, p (L g x) = L₀ g (p x))
  (low : ∀ v, LowTerms p (F.pos v) (G.pos v))
  (surj : Function.Surjective p)
  (compare : ∀ v, LocalComparison (G.pos v))

include nil pos ker act low surj compare in
theorem align_global (x y : F.X)
    (hx : F.differential₁ x ∈ I • (⊤ : Submodule E F.Y))
    (hy : F.differential₁ y ∈ I • (⊤ : Submodule E F.Y))
    (eq : ∃ w, d0 L₀ w = p ∘ x.val.1 - p ∘ y.val.1) :
    ∃ w, x - (y + F.differential₀ w) ∈ I • (⊤ : Submodule E F.X) := by
  let z : G.X := ⟨_,reduce_one F G low (x-y)⟩
  have hz : G.differential₁ z = 0 := by
    apply (reduce_cycle F G low nil pos ker act _).mpr
    rw [map_sub]
    exact Submodule.sub_mem _ hx hy
  obtain ⟨u,hu⟩ := eq
  have eq' : d0 L₀ u = z.val.1 := by
    change d0 L₀ u = (oneAdd A p (x.val-y.val)).1
    rw [hu,map_sub]; rfl
  obtain ⟨w,hw⟩ := lift_principal G compare z hz u eq'
  obtain ⟨a,ha⟩ := lift_bottom F G low surj w
  refine ⟨a,?_⟩
  rw [← sub_sub, ← one_zero_iff F nil pos ker]
  change oneAdd A p ((x-y).val - BarSymmetry.bottom A L a.val.1 a.val.2) = 0
  rw [map_sub,sub_eq_zero,bottom_map A act,ha]
  exact congrArg Subtype.val hw.symm


variable [StarRing E] {B : Cups δ}
  {J : ℕ → Type*} [∀ i, AddCommGroup (J i)] [∀ i, Module E (J i)]
  {P' : Type*} [AddCommGroup P'] [Module E P'] {M' : Matrix ι ι E}
  {g' : F.Y →ₗ[E] J 0} {τ' : ∀ i, J i →ₗ[E] J (i+1)} {j' : P' →ₗ[E] J 0}
  {h' : (ι → E) →ₗ[E] F.X} {B' : Cups F.differential₁}
  {U : Tail.Model F.differential₀ F.differential₁ g' τ' j' (action M')}

include nil pos ker act low surj compare in
/-- Equality of ordinary global cohomology classes suffices to align
the actual representatives, without compatibility at the level of
correction cochains or auxiliary contractions. -/
theorem align_models (src : Presentation.IsPresentation I t h B T)
    (dst : Presentation.IsPresentation I t h' B' U)
    (f₁ : X →ₗ[E] F.X) (f₂ : Y →ₗ[E] F.Y)
    (comm : ∀ x, F.differential₁ (f₁ x) = f₂ (δ x))
    (eq : ∀ i, ∃ w, d0 L₀ w = p ∘ (f₁ (h (Pi.single i 1))).val.1 -
      p ∘ (h' (Pi.single i 1)).val.1) (i : ι) :
    ∃ w, f₁ (h (Pi.single i 1)) - (h' (Pi.single i 1) + F.differential₀ w) ∈
      I • (⊤ : Submodule E F.X) := by
  refine align_global F G nil pos ker act low surj compare _ _ ?_
    (prescribed_closed dst i) (eq i)
  rw [comm]
  exact map_filtration f₂ (prescribed_closed src i)

end Selmer.Transfer

#print axioms Selmer.Transfer.align_models
