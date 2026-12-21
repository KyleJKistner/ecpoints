import Bridge.CyclicRankGrowth

/-!
# A quantitative first layer bound

At k = 0 the entire cyclic group is the relative fibre, so the old
field is the rational field. The uniform factor is exactly p - 1.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200

namespace ECPoints.CyclicRank
open OAI.NumberTheory.RankCircuits.XL North
open Function ECPoints.Global ECPoints.Curve
open scoped Classical Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (χ : Additive GQ →+ Layer p 0)
  (D : RelativeVariety.Model E p 0 χ)
  (F : IntermediateField ℚ QB)
  (top : ∀ g : GQ, g ∈ F.fixingSubgroup ↔ χ (.ofMul g) = 0)
  (sur : Surjective χ)
  (R : Coef.Model p.val (p.val ^ (0+1)))

local notation "X" => (SAV.AbVar.SelInf D.variety ℚ p.val →+ SAV.Selmer.QpZp p.val)

include top sur in
theorem rank_first
    [Module R.A (X)] [Module (ZMod p) ((X) ⧸ Adic.tangent R.C (X))] :
    Module.finrank ℤ ((variety E).Point F) ≤ Module.finrank ℤ ((variety E).Point ℚ) +
      (p.val - 1) * Module.finrank (ZMod p) ((X) ⧸ Adic.tangent R.C (X)) := by
  let K : IntermediateField ℚ QB := ⊥
  let : NumberField K := NumberField.of_module_finite ℚ (⊥ : IntermediateField ℚ QB)
  have old (g : GQ) : g ∈ K.fixingSubgroup ↔ χ (.ofMul g) ∈ Fibre p 0 := by
    rw [show K = ⊥ from rfl,IntermediateField.fixingSubgroup_bot]
    exact iff_of_true (Subgroup.mem_top _) ((RelativeTwist.kernel_iff _ _).mpr
      (by rw [pow_zero];exact one_dvd _))
  have he : Module.finrank ℤ ((variety E).Point K) =
      Module.finrank ℤ ((variety E).Point ℚ) :=
    congrArg Cardinal.toNat (stable_bot (variety E))
  have hd : Nat.totient (p.val ^ (0+1)) = p.val - 1 := by
    rw [pow_one,Nat.totient_prime p.property]
  rw [← he,← hd]
  exact rank_growth E p 0 χ D K F top old sur R

end ECPoints.CyclicRank

#print axioms ECPoints.CyclicRank.rank_first
