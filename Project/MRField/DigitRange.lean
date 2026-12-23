import MRField.NearbyLengths
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Bounding the orders of first digits by one residual group
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace MRField.LiftGap
open Finset MRChecks.Windows
open scoped Classical
variable {M U : Type} [AddCommGroup M] [AddCommGroup U]
  {D : AddMonoid.End M} {E : AddMonoid.End U} {l : ℕ}
  [Finite D.ker] [Finite E.ker]

omit [Finite D.ker] in
theorem finite_next (f : M →+ U) [Finite f.ker] (P : AddSubgroup U) [Finite P] :
    Finite (P.comap f) := by
  let g : P.comap f →+ P := (f.comp (P.comap f).subtype).codRestrict _ (fun z => z.prop)
  refine g.finite_iff_finite_ker_range.mpr ⟨?_,inferInstance⟩
  let i : g.ker → f.ker := fun z => ⟨z.val.val,congrArg Subtype.val
    (show g z.val = 0 from z.prop)⟩
  exact Finite.of_injective i fun x y h => Subtype.ext (Subtype.ext (by have e := congrArg Subtype.val h; exact e))

theorem finite_levels (D : AddMonoid.End M) [Finite D.ker] (n : ℕ) :
    Finite (level D n) := by
  induction n with
  | zero => rw [level.zero]; infer_instance
  | succ n ih =>
    rw [level,pow_succ]
    exact finite_next D (level D n)

theorem card_formula (f : M →+ U) :
    Nat.card M = Nat.card f.range * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

theorem divides_kernel [Finite M] (d : M →+ M) (f : M →+ U) (zero : ∀ x, f (d x) = 0) :
    Nat.card f.range ∣ Nat.card d.ker := by
  have h : d.range ≤ f.ker := by
    rintro _ ⟨x,rfl⟩
    exact zero x
  have pos : 0 < Nat.card d.range := Nat.card_pos
  apply Nat.dvd_of_mul_dvd_mul_left pos
  rw [← card_formula d,card_formula f,mul_comm _ (Nat.card f.ker)]
  exact Nat.mul_dvd_mul_right (AddSubgroup.card_dvd_of_le h) _

omit [Finite D.ker] in
theorem divides_ambient (S : AddSubgroup M) [Finite S]
    (stable : ∀ x ∈ S, D x ∈ S) (b : M →+ U) (zero : ∀ x ∈ S, b (D x) = 0) :
    Nat.card (b.comp S.subtype).range ∣ Nat.card D.ker := by
  let d : S →+ S := (D.comp S.subtype).codRestrict _ fun x => stable _ x.prop
  have h := divides_kernel d (b.comp S.subtype) (fun x => zero _ x.prop)
  let g : d.ker →+ D.ker :=
    (S.subtype.comp d.ker.subtype).codRestrict _ fun x => congrArg Subtype.val
      (show d x.val = 0 from x.prop)
  exact h.trans (AddSubgroup.card_dvd_of_injective g
    (fun _ _ h => Subtype.ext (Subtype.ext (by have e := congrArg Subtype.val h; exact e))))

end MRField.LiftGap
#print axioms MRField.LiftGap.divides_ambient
