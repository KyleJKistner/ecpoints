import Bridge.CommonHistoryOutsideEnvelope
import Bridge.IrreducibleAssembly

/-!
# A simultaneous conductor tail bound with moving thresholds
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7900

namespace ECPoints.Conductor.HaarFinite.Outside
open ECPoints.Statement ECPoints.PowerLocal Tame
open OAI.NumberTheory.RankCircuits.XL North
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}
  (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

open ECPoints.CyclicRank ECPoints.Curve
open ECPoints.Global.NorthBridge ECPoints.Global.NorthBridge.Signed
open ECPoints.Global.RelativeVariety.Residues ECPoints.RelativeTwist.Prime
open Selmer.Primitive
open scoped ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (hi : (residual E p).IsIrreducible)
local notation "C₀" => Multiplicative (ZMod p.val)
local notation "λ₀" => MulEquiv.toMonoidHom (firstMap p)
variable (f : GQ →* Multiplicative (ZMod p.val))

include hp in
theorem integerEnvelope.tail (h : integerEnvelope p E) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ g : ℕ, 0 < g →
    ((p.val : ℝ)^2)^(200*g) ≤ Real.log (Real.log X) → ∀ d : ℕ,
    uniformProb (MarkedSpace (C₀) X)
      (fun φ => d < signedDim E p ((λ₀).comp φ.val)) ≤
      K * Real.exp (C * (g : ℝ)^2 - g * (d : ℝ) * Real.log (p.val : ℝ)) := by
  obtain ⟨C,K,hC,hK,hX⟩ := h
  refine ⟨C,K,hC,hK,?_⟩
  filter_upwards [hX] with X hx
  intro g hg cut d
  have hp1 : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have pp : 0 < (p.val : ℝ) := zero_lt_one.trans hp1
  have cyc : IsPGroup p.val (C₀) :=
    IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card,ZMod.card])
  let D : MarkedExt (C₀) → ℕ := fun φ => signedDim E p ((λ₀).comp φ.val)
  let A : MarkedExt (C₀) → ℝ := fun φ => (p.val : ℝ)^(g * D φ)
  have enc : (fun φ => d < D φ) = (fun φ => (p.val : ℝ)^(g*d) < A φ) := by
    funext φ
    exact propext (((pow_lt_pow_iff_right₀ hp1).trans (Nat.mul_lt_mul_left hg)).symm)
  change uniformProb _ (fun φ => d < D φ) ≤ _
  rw [enc]
  refine (uniformProb_gt_le_expect_div (markedSpace_finite (Patching.marked_kw p hp cyc) X)
    (f := A) (fun φ _ => pow_nonneg pp.le _) (pow_pos pp _)).trans
      ((div_le_div_of_nonneg_right (hx g hg cut) (pow_pos pp _).le).trans_eq ?_)
  rw [Real.exp_sub,← mul_div_assoc,← Nat.cast_mul,Real.exp_nat_mul,Real.exp_log pp]

#print axioms integerEnvelope.tail

end ECPoints.Conductor.HaarFinite.Outside
