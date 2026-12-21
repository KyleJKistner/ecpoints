import Bridge.Points
import Bridge.ShaRank

/-!
# Corank and finite-level rank tests on an actual elliptic curve

Use the complete OpenAI Sha theorem and the natural point comparison.
The comparison of two fields needs no single uniform bound on Sha
as the second field varies.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace ECPoints.Curve
open SAV Filter
open OAI.NumberTheory.RankCircuits.XL.Reef

variable {k : Type} [Field k] [NumberField k]
  (E : WeierstrassCurve k) [E.IsElliptic]
  (K L : Type) [Field K] [Algebra k K] [NumberField K]
  [Field L] [Algebra k L] [NumberField L] (p : ℕ) [Fact p.Prime]

abbrev basePoints := Pt (E.map (algebraMap k K))
abbrev rank := Module.finrank ℤ (basePoints E K)

theorem finite_generation : Module.Finite ℤ (basePoints E K) := by
  let : MW := SAV.mordellWeil
  have := MW.fg (variety E) K
  exact Module.Finite.equiv (points E K).toIntLinearEquiv

theorem finite_sha : Finite ((variety E).Sha K) := by
  let : ShaFinite := SAV.afterBaseChange
  exact ShaFinite.finite (variety E) K

theorem corank_eq :
    SAV.Selmer.corank p ((variety E).SelInf K p) = Module.rank ℤ (basePoints E K) := by
  obtain ⟨_,_,⟨κ,hκ,_⟩,⟨ρ,hρ,_⟩,h⟩ := SAV.cor10 k (variety E) K p
  exact (h κ ρ hκ hρ).2.2.2.1.trans (points_rank E)

theorem rank_test (m i : ℕ) (hi : Count.cap (variety E) K < p^(i+1)) :
    rank E K + m ≤ rank E L ↔
      ∀ j, p^m * Count.step (variety E) K p i ≤ Count.step (variety E) L p j := by
  have h := Count.rank_test (variety E) K L p m i hi
  unfold Count.rk at h
  rw [points_finrank, points_finrank] at h
  exact h

theorem rank_eventual (m : ℕ) :
    ∀ᶠ i in atTop, (rank E K + m ≤ rank E L ↔
      p^m * Count.step (variety E) K p i ≤ Count.step (variety E) L p i) := by
  have h := Count.rank_eventual (variety E) K L p m
  unfold Count.rk at h
  rw [points_finrank, points_finrank] at h
  exact h

end ECPoints.Curve
#print axioms ECPoints.Curve.finite_generation
#print axioms ECPoints.Curve.finite_sha
#print axioms ECPoints.Curve.corank_eq
#print axioms ECPoints.Curve.rank_test
#print axioms ECPoints.Curve.rank_eventual
