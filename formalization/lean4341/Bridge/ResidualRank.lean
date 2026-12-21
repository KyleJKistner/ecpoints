import Bridge.LevelComparison
import Bridge.CurveRank

/-!
# Rank bounds from the residual Selmer space

At an odd prime the exact defect of the rank bound is measured by
rational p-torsion and the p-kernel in Sha. At an irreducible prime
only the latter term remains.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4400

namespace ECPoints.Curve
open SAV Profile
open OAI.NumberTheory.RankCircuits.XL North
open scoped ECPoints.Tate
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

abbrev residualDimension := Module.finrank (ZMod p) (residualSel E p)

theorem rank_defect (hp : 3 ≤ p.val) :
    p.val ^ residualDimension E p =
      size (Count.tors (variety E) ℚ) p.val 1 * p.val ^ rank E ℚ *
      size ((variety E).Sha ℚ) p.val 1 := by
  let : MW := SAV.mordellWeil
  have := MW.fg (variety E) ℚ
  have := residualSel_finite E p
  have h := Count.level_count (variety E) ℚ p.val 1
  unfold Count.level Count.rk at h
  rw [pow_one, points_finrank, ← Nat.card_congr (archiveSelmer E p hp).toEquiv,
    Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod] at h
  exact h

theorem rank_le_residual (hp : 3 ≤ p.val) : rank E ℚ ≤ residualDimension E p := by
  have d : p.val ^ rank E ℚ ∣ p.val ^ residualDimension E p := by
    rw [rank_defect E p hp]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  exact (pow_le_pow_iff_right₀ p.property.one_lt).mp
    (Nat.le_of_dvd (pow_pos p.property.pos _) d)

theorem rank_defect_irred (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    p.val ^ residualDimension E p =
      p.val ^ rank E ℚ * size ((variety E).Sha ℚ) p.val 1 := by
  have hzero : ∀ x : T (Count.tors (variety E) ℚ) p.val 1, x = 0 := by
    intro x
    have hx := (torsion _ _ _ _).mp x.property
    rw [pow_one] at hx
    exact Subtype.ext (Subtype.ext (no_p_torsion E p hi x.val.val
      (congrArg Subtype.val hx)))
  have : Subsingleton (T (Count.tors (variety E) ℚ) p.val 1) :=
    ⟨fun x y => (hzero x).trans (hzero y).symm⟩
  have he : size (Count.tors (variety E) ℚ) p.val 1 = 1 := by
    exact Nat.card_eq_one_iff_unique.mpr ⟨this,inferInstance⟩
  rw [rank_defect E p hp,he,one_mul]

theorem sharp_iff (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    residualDimension E p = rank E ℚ ↔ Subsingleton (T ((variety E).Sha ℚ) p.val 1) := by
  rw [← (pow_right_strictMono₀ p.property.one_lt).injective.eq_iff, rank_defect_irred E p hp hi]
  constructor
  · intro h
    have he : size ((variety E).Sha ℚ) p.val 1 = 1 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos p.property.pos _) (h.trans (mul_one _).symm)
    exact (Nat.card_eq_one_iff_unique.mp he).1
  · intro h
    have he : size ((variety E).Sha ℚ) p.val 1 = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨h,inferInstance⟩
    rw [he,mul_one]

end ECPoints.Curve

#print axioms ECPoints.Curve.rank_le_residual
#print axioms ECPoints.Curve.rank_defect_irred
#print axioms ECPoints.Curve.sharp_iff
