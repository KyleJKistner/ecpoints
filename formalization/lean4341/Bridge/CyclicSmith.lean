import Bridge.CyclicHeight
import Bridge.HaarFiniteKW
import Bridge.HaarFiniteSlice

/-!
# A direct route to cyclic moment domination

Only integer exponents at least one are needed from A. Smith,
The distribution of ℓ^∞-Selmer groups in degree ℓ twist families II,
Theorem 1.1. We keep that external theorem and the conductor–discriminant
formula as explicit hypotheses. The comparison uses the rank over the
field itself, so no Selmer moment or choice of local twist is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8300

namespace ECPoints.Conductor.Fields
open ECPoints.Statement ECPoints.Curve HaarFinite
open OAI.NumberTheory.RankCircuits.XL North Filter
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

def topRank (F : IntermediateField ℚ QB) : ℝ :=
  (Module.rank ℤ ((variety E).Point F)).toNat

def SmithRank : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ m : ℕ, 0 < m → ∀ H : ℝ, C < H → (m : ℝ) < c * Real.log (Real.log (Real.log H)) →
      (∑' F : discSample p H, Real.exp (m * topRank E F.1)) ≤
        Real.exp (C * m^2) * Nat.card (discSample p H)

theorem cyclic_finite (hp : 3 ≤ p.val) (X : ℝ) :
    (MarkedSpace (Multiplicative (ZMod p.val)) X).Finite := by
  apply markedSpace_finite (Patching.marked_kw p hp ?_)
  exact IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card,ZMod.card])

theorem bounded (hp : 3 ≤ p.val) (formula : ConductorDiscriminant p)
    (smith : SmithRank E p) {m : ℕ} (hm : 0 < m) :
    ∃ M : ℝ, ∀ᶠ X : ℝ in atTop,
      uniformExpect (MarkedSpace (Multiplicative (ZMod p.val)) X)
        (fun φ => Real.exp (m * topRank E (fixedField φ))) ≤ M := by
  obtain ⟨c,C,hc,_,b⟩ := smith
  refine ⟨Real.exp (C * m^2), ?_⟩
  have h : Tendsto (fun X : ℝ => X^(p.val-1)) atTop atTop :=
    tendsto_pow_atTop (degree_pos p).ne'
  have hr := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp h))).const_mul_atTop hc
  filter_upwards [eventually_ge_atTop (0:ℝ),h.eventually (eventually_gt_atTop C),
    hr.eventually (eventually_gt_atTop (m:ℝ))] with X hx hl hb
  let H := X^(p.val-1)
  refine (transfer p formula hx (cyclic_finite p hp X)
    (fun F => Real.exp (m * topRank E F))).trans_le ?_
  unfold uniformExpect
  by_cases he : Nat.card (discSample p H) = 0
  · rw [show Nat.card (discSample p (X^(p.val-1))) = 0 from he,Nat.cast_zero,div_zero]
    exact (Real.exp_pos _).le
  · have ht : 0 < (Nat.card (discSample p H) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
    exact (div_le_iff₀ ht).mpr (b m hm H hl hb)

theorem cyclic_of_smith (hp : 3 ≤ p.val) (formula : ConductorDiscriminant p)
    (smith : SmithRank E p) : CyclicBound E p := by
  refine ⟨fun φ => topRank E (fixedField φ),fun φ => sub_le_self _ (Nat.cast_nonneg _),?_⟩
  intro v hv
  obtain ⟨m,hm⟩ := exists_nat_gt v
  obtain ⟨M,h⟩ := bounded E p hp formula smith (Nat.cast_pos.mp (hv.trans hm))
  refine ⟨M,?_⟩
  filter_upwards [h] with X hx
  refine (uniformExpect_mono (cyclic_finite p hp X) ?_).trans hx
  intro φ _
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg _))

end ECPoints.Conductor.Fields

#print axioms ECPoints.Conductor.Fields.cyclic_finite
#print axioms ECPoints.Conductor.Fields.bounded
#print axioms ECPoints.Conductor.Fields.cyclic_of_smith
