import MRField.DigitRange

/-!
# Bounding the long drops without counting any short multiplicities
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
theorem high_dvd (c : Compare D E l) :
    Nat.card (digits E l) ∣ Nat.card D.ker := by
  let S := (level E (l+1)).map c.into
  have := finite_levels E (l+1)
  let f : level E (l+1) → S := fun x => ⟨c.into x.val,x.val,x.prop,rfl⟩
  have on : Function.Surjective f := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  have : Finite S := Finite.of_surjective f on
  have stable : ∀ x ∈ S, D x ∈ S := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨E x,?_,c.fst x⟩
    change (E ^ (l+1)) (E x) = 0
    rw [← end_mul,← pow_succ,pow_succ' E (l+1),end_mul,
      (level.mem _ _).mp hx,map_zero]
  have zero : ∀ x ∈ S, c.back (D x) = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [c.snd,c.recover,← end_mul,← pow_succ']
    exact hx
  apply dvd_trans _ (divides_ambient S stable c.back zero)
  apply AddSubgroup.card_dvd_of_le
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨⟨c.into x,x,hx,rfl⟩,c.recover x⟩

end MRField.LiftGap
#print axioms MRField.LiftGap.high_dvd
