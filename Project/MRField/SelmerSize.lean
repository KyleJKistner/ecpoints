import MRField.FieldLadder
import MRField.FiniteTwist
import Mathlib.GroupTheory.PGroup

/-!
# The exact residual size of the twisted Kummer cocycle group
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

namespace Change
open Orbit
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
    {p a : ℕ} [hp : Fact p.Prime] (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)

abbrev residual (A : AbVar k) (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ) :=
  ↥(parameter A φ hc).ker

theorem torsion (hc : IsLocallyConstant φ) (z : residual A φ hc) : p • z = 0 := by
  have hz : z.val ∈ selmer A φ hc 1 := by rw [selmer,level.one]; exact z.prop
  apply Subtype.ext
  apply Subtype.ext
  funext g
  have h := killed A φ hc (n := 1) ⟨z.val,hz⟩ g
  rw [pow_one] at h
  exact h

theorem p_group (hc : IsLocallyConstant φ) :
    IsPGroup p (Multiplicative (residual A φ hc)) := by
  intro z
  refine ⟨1,Multiplicative.toAdd.injective ?_⟩
  rw [pow_one]
  exact torsion A φ hc z.toAdd

def dimension (hc : IsLocallyConstant φ) : ℕ := Nat.log p (Nat.card (residual A φ hc))

variable [Finite (parameter A φ hc).ker]

theorem size : Nat.card (residual A φ hc) = p ^ dimension A φ hc := by
  obtain ⟨r,hr⟩ := IsPGroup.iff_card.mp (p_group A φ hc)
  change Nat.card (residual A φ hc) = _ at hr
  rw [dimension,hr,Nat.log_pow hp.out.one_lt]

theorem count_drops :
    (LiftGap.lengths (parameter A φ hc)).card ≤ dimension A φ hc :=
  MRScout.FieldLadder.rank_bound _ hp.out (dvd_of_eq (size A φ hc))

end Change
end MRField
#print axioms MRField.Change.count_drops
