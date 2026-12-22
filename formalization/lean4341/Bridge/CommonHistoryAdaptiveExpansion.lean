import Bridge.CommonHistoryAdaptiveExchange

/-!
# Projected expansion of an arbitrary masked row
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {I : Type}
  {S : PrimeSet} {X Y : ℝ} {p : Nat.Primes} {n : ℕ}


open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
open FrobeniusAverage
namespace Sites

open PairSchedule PairSchedule.Adaptive
open ECPoints.Global.RelativeVariety.Residues
open scoped ECPoints.Tate
variable {m l r : ℕ}

namespace PatchingRow
open ECPoints.PowerLocal.Replacement
variable [Fintype I]

variable (T : PrimeSet) (a : Coordinates p n G X)
  (D : Box.Data G ({p} ∪ T) (adjusted T a) I) (c d : D.Config)
  {k : ℕ} (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))

theorem factorized (hG : IsPGroup p.val G) :
    ℓ.comp (redrawn T a (D.build d)).val = ℓ.comp (redrawn T a (D.build c)).val *
      (ℓ.comp (inside D d) / ℓ.comp (inside D c)) := by
  rw [← mul_div_assoc,eq_comm,div_eq_iff_eq_mul,eq_comm]
  apply MonoidHom.ext
  intro g
  have e := DFunLike.congr_fun (exchange T a D d c hG) g
  simpa only [MonoidHom.comp_apply,MonoidHom.mul_apply,map_mul] using congrArg ℓ e

theorem inside_ratio (b : I → Bool) :
    ℓ.comp (inside D (Selmer.Exposure.pick b c d)) / ℓ.comp (inside D c) =
      ∏ i, (Adaptive.projection ℓ (d i).val / Adaptive.projection ℓ (c i).val) ^ (b i).toNat := by
  apply MonoidHom.ext
  intro g
  simp only [inside,MonoidHom.div_apply,MonoidHom.comp_apply,MonoidHom.finsetProd_apply,
    MonoidHom.pow_apply,map_prod,← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hb : b i <;> simp [Selmer.Exposure.pick,hb,← projected,MonoidHom.comp_apply]

theorem expand (hG : IsPGroup p.val G) {J : Type} [Fintype J] (u : J ↪ I) (b : J → Bool) :
    ℓ.comp (redrawn T a (D.build (Selmer.Exposure.pick (extendBits u b) c d))).val =
    ℓ.comp (redrawn T a (D.build c)).val *
      ∏ j, (Adaptive.projection ℓ (d (u j)).val / Adaptive.projection ℓ (c (u j)).val) ^
        (b j).toNat := by
  rw [factorized T a D c _ ℓ hG,inside_ratio,prod_extendBits u b
    (fun i => Adaptive.projection ℓ (d i).val / Adaptive.projection ℓ (c i).val)]

end PatchingRow

end Sites
end ECPoints.Exclusion.Pair
