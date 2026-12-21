import Bridge.CyclicDiscLower
import Bridge.PowerExposureInputs

/-!
# Field-ordered exponential moments for the realized stability theorem

The transfer is exact for the whole conductor sample. A cofinal set
of bounded exponential moments of the field rank suffices. One option
is the integer-exponent assertion of Smith II, Theorem 1.1, which is
kept external. Another is the signed Selmer bound.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000

namespace ECPoints.Conductor.Fields
open ECPoints.Statement ECPoints.Curve HaarFinite
open OAI.NumberTheory.RankCircuits.XL North Filter
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

theorem field_transfer (hp : 3 ≤ p.val) {X : ℝ} (hx : 0 ≤ X)
    (f : IntermediateField ℚ QB → ℝ) :
    uniformExpect (MarkedSpace (Multiplicative (ZMod p.val)) X) (f ∘ fixedField) =
      uniformExpect (discSample p (X^(p.val - 1))) f :=
  transfer p (conductor_discriminant p hp) hx (cyclic_finite p hp X) f

def CofinalRank : Prop :=
  ∀ v : ℝ, 0 < v → ∃ m M : ℝ, v ≤ m ∧ ∀ᶠ H : ℝ in atTop,
    uniformExpect (discSample p H) (fun F => Real.exp (m * topRank E F)) ≤ M

theorem cyclic_of_cofinal (hp : 3 ≤ p.val) (h : CofinalRank E p) : CyclicBound E p := by
  refine ⟨fun φ => topRank E (fixedField φ),fun φ => sub_le_self _ (Nat.cast_nonneg _),?_⟩
  intro v hv
  obtain ⟨m,M,hm,hM⟩ := h v hv
  refine ⟨M,?_⟩
  have ht : Tendsto (fun X : ℝ => X^(p.val-1)) atTop atTop :=
    tendsto_pow_atTop (degree_pos p).ne'
  filter_upwards [eventually_ge_atTop (0:ℝ),ht.eventually hM] with X hx hb
  refine (uniformExpect_mono (cyclic_finite p hp X) ?_).trans
    ((field_transfer p hp hx (fun F => Real.exp (m * topRank E F))).trans_le hb)
  intro φ _
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))

theorem rank_bound (hp : 3 ≤ p.val) (h : SmithRank E p) : CyclicBound E p :=
  cyclic_of_smith E p hp (conductor_discriminant p hp) h

end ECPoints.Conductor.Fields

namespace ECPoints.Conductor.HaarFinite
open ECPoints.Statement ECPoints.Curve ECPoints.Global.RelativeVariety
open ECPoints.CyclicRank Fields
open scoped Classical Fin.CommRing

/-- All three conclusions. Counts, switch tests and one rank estimate
are explicit hypotheses. The sieve and conductor formula are proved. -/
theorem realized_of_exposure
    (h : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
      (_hi : (residual E p).IsIrreducible)
      (G : Type) [CommGroup G] [Fintype G] (_hG : IsPGroup p.val G) [Nontrivial G],
      ExposureInputs E p hp G)
    (rank : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (_hp : 3 ≤ p.val)
      (_hi : (residual E p).IsIrreducible),
      SignedMoments E p ∨ SmithRank E p ∨ CofinalRank E p) : TheoremIrreducibleRealized := by
  intro E hE p hp hi G cG fG hG nG
  obtain ⟨stab,law⟩ := stability_of_exposure E p hp hi hG (h E p hp hi G hG)
  refine ⟨stab,fun e => cyclic_of_stable E p (Tame.marked_sieve G p hp hG) stab e ?_,law⟩
  rcases rank E p hp hi with b | b | b
  · exact bound_of_signed E p hp hi b
  · exact rank_bound E p hp b
  · exact cyclic_of_cofinal E p hp b

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.Fields.field_transfer
#print axioms ECPoints.Conductor.Fields.rank_bound
#print axioms ECPoints.Conductor.HaarFinite.realized_of_exposure
