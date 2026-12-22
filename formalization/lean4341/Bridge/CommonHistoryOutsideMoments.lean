import Bridge.CommonHistoryOutsideSigned

/-!
# Cofinal integer moments imply all real exponential tests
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

/-- A single moment on all prime-order characters, including the
trivial character, ordered by height outside p and T. -/
def powerBound (g : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ X : ℝ in atTop, (∑' f : ↥(sample p T (C₀) X),
    (fixedSize p E f.val : ℝ)^g) ≤ C * (Nat.card (sample p T (C₀) X) : ℝ)

/-- Only unboundedly many integer powers are required. Both C and
the threshold for X may depend on the chosen power. -/
def fixedMoments : Prop :=
  ∃ T : PrimeSet, ∀ n : ℕ, ∃ g ≥ n, powerBound p T E g

include hp hi

theorem dominate (hf : IsLocallyConstant f) {v : ℝ} {g : ℕ}
    (hle : v ≤ (g : ℝ) * Real.log (p.val : ℝ)) :
    Real.exp (v * (signedDim E p ((λ₀).comp f) : ℝ)) ≤ (fixedSize p E f : ℝ)^g := by
  rw [size_eq p hp E hi f hf, Nat.cast_pow,
    ← Real.exp_log (show 0 < (p.val : ℝ) by exact_mod_cast p.property.pos),
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans_eq (by ring)

theorem signed_moments (mom : fixedMoments p E) : SignedMoments E p := by
  obtain ⟨S,hS⟩ := mom
  intro v _
  have hlog : 0 < Real.log (p.val : ℝ) := Real.log_pos (by exact_mod_cast p.property.one_lt)
  obtain ⟨n,hn⟩ := exists_nat_gt (v / Real.log (p.val : ℝ))
  obtain ⟨g,hg,C,hC⟩ := hS n
  have hle : v ≤ (g : ℝ) * Real.log (p.val : ℝ) :=
    (div_le_iff₀ hlog).mp (hn.le.trans (Nat.cast_le.mpr hg))
  have cyc : IsPGroup p.val (C₀) :=
    IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card,ZMod.card])
  exact ⟨_,transfer p S hp cyc
    (fun φ => Real.exp (v * (signedDim E p ((λ₀).comp φ.val) : ℝ)))
    (fun χ => (fixedSize p E χ : ℝ)^g) (fun _ _ => by positivity)
    (fun φ => dominate p hp E hi φ.val (Tame.marked_lc φ) hle) hC⟩

theorem cyclic (mom : fixedMoments p E) : CyclicBound E p :=
  bound_of_signed E p hp hi (signed_moments p hp E hi mom)

#print axioms dominate
#print axioms signed_moments
#print axioms cyclic

end ECPoints.Conductor.HaarFinite.Outside
