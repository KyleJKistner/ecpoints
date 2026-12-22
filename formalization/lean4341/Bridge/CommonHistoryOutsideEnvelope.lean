import Bridge.CommonHistoryOutsideNormalized

/-!
# A single cutoff for all admissible integer moments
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

/-- Simultaneous form of the conductor estimate. The threshold for X
is independent of the integer g in the indicated range. -/
def integerEnvelope : Prop :=
  ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ g : ℕ, 0 < g →
    ((p.val : ℝ)^2)^(200*g) ≤ Real.log (Real.log X) →
    uniformExpect (MarkedSpace (C₀) X)
      (fun φ => (p.val : ℝ)^(g * signedDim E p ((λ₀).comp φ.val))) ≤ K * Real.exp (C * (g : ℝ)^2)

include hp hi

theorem SmithII.envelope (h : SmithII p E) : integerEnvelope p E := by
  obtain ⟨S,C,hC,h⟩ := h.cancel p E hi
  have cyc : IsPGroup p.val (C₀) :=
    IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card,ZMod.card])
  let K := overhead p S cyc + 1
  have k0 := overhead_nonneg p S cyc
  have hk : 0 < K := add_pos_of_nonneg_of_pos k0 zero_lt_one
  refine ⟨C,K,hC,hk,?_⟩
  filter_upwards [eventually_gt_atTop (30 : ℝ),ratio p S hp cyc,
    (marked_sieve (C₀) p hp cyc).nonempty] with X hX hs hx
  intro g hg cut
  let : Finite ↥(MarkedSpace (C₀) X) := (markedSpace_finite (Patching.marked_kw p hp cyc) X).to_subtype
  let : Nonempty ↥(MarkedSpace (C₀) X) := hx.to_subtype
  have pos : 0 < (Nat.card (MarkedSpace (C₀) X) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  apply (div_le_iff₀ pos).mpr
  have dom (φ : MarkedExt (C₀)) :
      (p.val : ℝ)^(g * signedDim E p ((λ₀).comp φ.val)) ≤ (fixedSize p E φ.val : ℝ)^g := by
    rw [size_eq p hp E hi φ.val (Tame.marked_lc φ),Nat.cast_pow,
      Nat.mul_comm g,pow_mul]
  have hs' := hs.trans (mul_le_mul_of_nonneg_right
    (show overhead p S cyc ≤ K from le_add_of_nonneg_right zero_le_one) pos.le)
  refine (sum_le p S hp cyc
    (fun φ => (p.val : ℝ)^(g * signedDim E p ((λ₀).comp φ.val)))
    (fun χ => (fixedSize p E χ : ℝ)^g) (fun _ _ => by positivity) dom X).trans
    ((h X hX g hg cut).trans
      ((mul_le_mul_of_nonneg_left hs' (Real.exp_pos _).le).trans_eq ?_))
  ring

#print axioms SmithII.envelope

end ECPoints.Conductor.HaarFinite.Outside
