import Bridge.LevelDivisibility
import Bridge.Residual

/-!
# Comparison with the killed subgroup of the infinite Selmer group

The kernel from rational torsion vanishes when the residual
representation is irreducible. The range comparison holds for all primes.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4100

namespace ECPoints.Bridge
open SAV
variable {k : Type} [Field k] [CharZero k] (A : AbVar k)
  (K : Type) [Field K] [Algebra k K] [NumberField K] (p : ℕ) [Fact p.Prime]

theorem level_injective (hp : ∀ x : A.Point K, p • x = 0 → x = 0) (n : ℕ) :
    Function.Injective (A.ofLevel K p n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨P,a,ha,rfl⟩ := (level_kernel A K p n x).mp hx
  have hzero : P = 0 := by
    clear hx
    induction a with
    | zero => simpa using ha
    | succ a ih =>
      rw [pow_succ',mul_smul] at ha
      exact ih (hp _ ha)
  rw [hzero,map_zero]

def levelEquiv (hp : ∀ x : A.Point K, p • x = 0 → x = 0) (n : ℕ) :
    A.Sel K (p^n) ≃+ Profile.T (A.SelInf K p) p n :=
  (AddMonoidHom.ofInjective (level_injective A K p hp n)).trans
    (AddEquiv.addSubgroupCongr (level_range A K p n))

end ECPoints.Bridge

namespace ECPoints.Curve
open OAI.NumberTheory.RankCircuits.XL North
open scoped ECPoints.Tate
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

def archiveTorsion (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible) :
    residualSel E p ≃+ Profile.T ((variety E).SelInf ℚ p.val) p.val 1 :=
  (archiveSelmer E p hp).trans (by
    have e := Bridge.levelEquiv (variety E) ℚ p.val (no_p_torsion E p hi) 1
    rw [pow_one] at e
    exact e)

end ECPoints.Curve

#print axioms ECPoints.Bridge.level_injective
#print axioms ECPoints.Curve.archiveTorsion
