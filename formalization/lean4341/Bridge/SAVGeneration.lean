import Bridge.CharacterGeneration
import Bridge.ShaRank

/-!
# Finite generation for every cyclotomic action on a geometric Selmer dual

The p-torsion of the geometric Selmer group is an image of finite-level
Selmer. Only this step needs the number-field theorems on points and Sha.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300

namespace ECPoints.Global.Characters
open SAV
open _root_.Selmer.Duality
attribute [local instance] SAV.mordellWeil SAV.afterBaseChange

variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (L : Type) [Field L] [Algebra k L] [NumberField L]
  (p : ℕ) [hp : Fact p.Prime]

theorem finite_torsion : Finite (Torsion (A.SelInf L p) (p : ℤ)) := by
  have := MW.fg A L
  have := ShaFinite.finite A L
  have : Finite (A.Sel L (p ^ 1)) := Nat.finite_of_card_ne_zero (Count.positive A L p 1).ne'
  have ft : Finite (Profile.T (A.SelInf L p) p 1) := by
    rw [← Bridge.level_range A L p 1]
    exact Finite.of_surjective _ (A.ofLevel L p 1).rangeRestrict_surjective
  let f : Torsion (A.SelInf L p) (p : ℤ) → Profile.T (A.SelInf L p) p 1 :=
    fun x => ⟨x.val, by
      rw [Profile.torsion,pow_one,← natCast_zsmul]
      exact x.property⟩
  exact Finite.of_injective f fun _ _ h => Subtype.ext (Subtype.mk.inj h)

theorem finite_sav (a : ℕ) (K : Coef.Model p (p ^ (a+1)))
    [Module K.A (A.SelInf L p →+ SAV.Selmer.QpZp p)] :
    Module.Finite K.A (A.SelInf L p →+ SAV.Selmer.QpZp p) :=
  finite_module p a K _ (A.torsion_selInf L p) (finite_torsion A L p)

end ECPoints.Global.Characters

#print axioms ECPoints.Global.Characters.finite_torsion
#print axioms ECPoints.Global.Characters.finite_sav
