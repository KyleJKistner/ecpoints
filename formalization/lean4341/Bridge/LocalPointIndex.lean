import Bridge.PadicChartIndex
import OAI.NumberTheory.RankCircuits.XL.North.Prime
import Bridge.WeierstrassCompact

/-!
# Local point group index for every elliptic curve over ℚ_q

Write G = E(ℚ_q) on the nonsingular affine model with the point at infinity.
Every nonzero integer n with v_q(n)=k satisfies #G/nG = q^k · #G[n].
In particular this supplies the local Kummer count for every prime p,
including q=p, q=2 and curves of bad reduction.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
namespace ECPoints.PadicChart
open Filter Topology OAI.NumberTheory.RankCircuits.XL.Reef

/-- The strict chart t=X/Y on a Weierstrass curve over a proper field. -/
def chart {F : Type*} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
    (E : WeierstrassCurve F) [E.IsElliptic] : Chart F (Pt E) where
  pt := Origin.point E
  par := Origin.par
  pt_zero := Origin.point_zero E
  par_zero := Origin.par_zero
  left := Origin.left E
  right := (Origin.subtraction E).2
  strict := Origin.strict_subtraction E
  finite := Origin.finiteIndex

open scoped OAI.NumberTheory.RankCircuits.XL

theorem point_index_of_norm (q : Nat.Primes) (E : WeierstrassCurve ℚ_[q]) [E.IsElliptic]
    (n k : ℕ) (hn : n ≠ 0) (hk : ‖(n : ℚ_[q])‖ = ‖(q.val : ℚ_[q]) ^ k‖) :
    Finite (AddSubgroup.torsionBy (Pt E) (n : ℤ)) ∧
    Finite (Pt E ⧸ (nsmulAddMonoidHom (α := Pt E) n).range) ∧
    Nat.card (Pt E ⧸ (nsmulAddMonoidHom (α := Pt E) n).range) =
      q.val^k * Nat.card (AddSubgroup.torsionBy (Pt E) (n : ℤ)) :=
  (chart E).index_of_norm n k hn hk

variable (p q : Nat.Primes) (E : WeierstrassCurve ℚ_[q]) [E.IsElliptic]

theorem point_torsion_finite : Finite (AddSubgroup.torsionBy (Pt E) (p.val : ℤ)) :=
  ((chart E).prime_index p.val p.property).1

theorem point_quotient_finite :
    Finite (Pt E ⧸ (nsmulAddMonoidHom (α := Pt E) p.val).range) :=
  ((chart E).prime_index p.val p.property).2.1

theorem point_index :
    Nat.card (Pt E ⧸ (nsmulAddMonoidHom (α := Pt E) p.val).range) =
      (if p = q then p.val else 1) * Nat.card (AddSubgroup.torsionBy (Pt E) (p.val : ℤ)) := by
  have he : p.val = q.val ↔ p = q := ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩
  simpa only [he] using ((chart E).prime_index p.val p.property).2.2

theorem point_index_self :
    Nat.card (Pt E ⧸ (nsmulAddMonoidHom (α := Pt E) q.val).range) =
      q.val * Nat.card (AddSubgroup.torsionBy (Pt E) (q.val : ℤ)) := by
  simpa using point_index q q E

end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.chart
#print axioms ECPoints.PadicChart.point_index_of_norm
#print axioms ECPoints.PadicChart.point_torsion_finite
#print axioms ECPoints.PadicChart.point_quotient_finite
#print axioms ECPoints.PadicChart.point_index
#print axioms ECPoints.PadicChart.point_index_self
