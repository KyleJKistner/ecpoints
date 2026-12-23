import MRField.FiniteLayout
import MRField.PossibleTable

/-! # Finiteness of every test, independent of the chosen lifts -/
noncomputable section
set_option autoImplicit false
namespace MRField.FinitePair.Data.Test
open MRChecks MRChecks.Power Finset MRChecks.Layout MRChecks.Indexing MRChecks.Blocks
open MRChecks.Directions MRChecks.Scored
variable {k l p colors : ℕ} [Fact p.Prime] {L R M N : Type}
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] {π : R}
    {D : Data π l k colors L M N} {t : Table k L} {i : Fin colors} {B : Set (Fin k)}
    (G : D.Test t i B p) {J : Finset (Fin k)} (s : Split J)


open scoped Classical
variable [Finite (M ⧸ multiples π (l+2) M)]

omit [Finite (M ⧸ multiples π (l+2) M)] in
theorem one_more (x y : D.P t i B)
    (h : x.val - y.val ∈ multiples π (l+2) M) : G.x.val x = G.x.val y := by
  obtain ⟨a,ha⟩ := h
  let z : D.P t i B :=
    ⟨π^(l+1) • a,(le_sup_right : multiples π (l+1) M ≤ D.P t i B) ⟨a,rfl⟩⟩
  have same : x - y = π • z := by
    apply Subtype.ext
    change x.val - y.val = π • (π^(l+1) • a)
    rw [ha,← mul_smul,← pow_succ']
  apply sub_eq_zero.mp
  rw [← map_sub,same,G.x.linear,G.x.zero,zero_smul]

theorem finite_first : Finite G.X := by
  choose f hf using G.onto
  let j (x : G.X) : M ⧸ multiples π (l+2) M := Submodule.Quotient.mk (f x).val
  apply Finite.of_injective j
  intro x y e
  exact (hf x).symm.trans ((G.one_more _ _ ((Submodule.Quotient.eq _).mp e)).trans (hf y))

theorem finite_second : Finite G.Y := by
  let _ := G.finite_first
  apply Finite.of_injective (fun y : G.Y => fun x : G.X => G.eval x y)
  intro y z eq
  by_contra ne
  obtain ⟨x,h⟩ := G.separates (y-z) (sub_ne_zero.mpr ne)
  apply h
  rw [map_sub]
  exact sub_eq_zero.mpr (congrFun eq x)

theorem finite_plan :
    Module.Finite (ZMod p) (G.plan s).V ∧ Module.Finite (ZMod p) (G.plan s).W := by
  let _ := G.finite_first
  let _ := G.finite_second
  exact ⟨Module.Finite.of_finite,Module.Finite.of_finite⟩

end MRField.FinitePair.Data.Test
#print axioms MRField.FinitePair.Data.Test.finite_plan
