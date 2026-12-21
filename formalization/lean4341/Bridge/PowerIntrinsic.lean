import Bridge.PowerLocalComparison
import Bridge.PowerDiagram

/-!
# Effective primes in the intrinsic relative Kummer space

The chart used for the Frobenius test and the intrinsic Kummer space
of relative tuples give the same subspace of ordinary local H¹.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 205000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal
open ECPoints.Global.NorthBridge
open ECPoints.Local.Points
open Selmer Primitive ContinuousFibre ArithDual.Audit ResidualRows
open scoped Matrix Topology ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)

theorem move_intrinsic {L R : GLoc q →* Module.End (ZMod p) (Fin 2 → ZMod p)}
    (h : L = R) (Y : Positive L (𝓝))
    (U : Submodule (ZMod p) (PlaceH1 R (𝓝)))
    (test : ∀ z : placeCycles L (𝓝), z.val ∈ localImage Y ↔ z.val ∈ precycles U) :
    Pos (movePositive p h.symm Y) = U := by
  subst L
  apply Submodule.ext
  intro x
  obtain ⟨z,rfl⟩ := (placeBoundaries R (𝓝)).mkQ_surjective x
  exact (Global.Transport.positive_iff Y z).symm.trans ((test z).trans (mem_precycles U z))

variable (d : ℕ) (K : Coef.Model p.val (p.val^(d+1)))
  (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))

abbrev decoded : Additive GQ →+ Fin (p.val^(d+1)) :=
  MonoidHom.toAdditiveLeft ((cyclic p d).symm.toMonoidHom.comp α)

abbrev localSpace : Submodule (ZMod p) (Curve.classesAt E p q) :=
  Higher.space E p d q ((decoded p d α).comp (MonoidHom.toAdditive (North.loc q)))

namespace Presentation
variable {E p d α} (D : Presentation E p d α)

omit [E.IsElliptic] in
theorem absolute_eq : Higher.absolute p d D.χ = decoded p d α := by
  apply AddMonoidHom.ext
  intro g
  apply (cyclic p d).injective
  exact (D.agrees g.toMul).trans ((cyclic p d).apply_symm_apply (α g.toMul)).symm

theorem test_eq : Higher.localTest E p d D.χ q = localSpace E p q d α := by
  unfold Higher.localTest localSpace
  rw [← D.absolute_eq]
  congr 1
  apply AddMonoidHom.ext
  intro j
  exact congrArg (fun g => D.χ (.ofMul g)) (loc_square D.s q j.toMul).symm

theorem intrinsic (hq : q ∈ MarkedData.active E p α) :
    D.localImage q K hq = localSpace E p q d α := by
  rw [← D.test_eq]
  exact move_intrinsic p q (Higher.local_rep E p d D.hp D.good K D.χ q)
    _ _ (Higher.chart_test E p d D.hp D.good K D.χ D.lc D.M (D.site q hq))

end Presentation
end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.Presentation.intrinsic
