import Bridge.ProcyclicPowerRealization
import Bridge.ProcyclicPowerCompareAdd

/-!
# A plain morphism suffices to realize the label comparison

Agreement with the two additive labelings forces additivity on geometric
points, hence group compatibility of the morphism. The structure of
group morphism and the rotation are both consequences.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100
set_option synthInstance.maxHeartbeats 220000

namespace ECPoints.Global.RelativeVariety
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve CategoryTheory
open Selmer Selmer.Primitive Selmer.Bar Selmer.FibreSubgroup KummerPreimage
open ECPoints.Global.CyclotomicVariety
open scoped MonObj Fin.CommRing Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
  {α : Additive GQ →+ Fin (p.val ^ (k+1))}
local notation "Qb" => AlgebraicClosure ℚ
local notation "Z₀" => ZMod (p.val ^ (k+1))
local notation "T" => SAV.Selmer.QpZp p.val

namespace Realization
variable {D : Model E p k α} {X : SAV.AbVar ℚ}
  {H : AddSubgroup (ZMod (p.val ^ (k+1)) → (variety E).Point (AlgebraicClosure ℚ))}
  {e : X.Point (AlgebraicClosure ℚ) ≃+ H} (c : Realization D X H e)
local notation "A₀" => D.variety
local notation "S₀" => X.SelInf ℚ p.val
local notation "S₁" => SAV.AbVar.SelInf (A₀) ℚ p.val

def ofMap (D : Model E p k α) (X : SAV.AbVar ℚ)
    (H : AddSubgroup ((Z₀) → (variety E).Point Qb))
    (e : X.Point Qb ≃+ H) (trace : ∀ x, x ∈ H ↔ Residues.traceCondition p k E x)
    (f : X.sch ⟶ D.variety.sch)
    (hf : ∀ x, Residues.geom D H trace (Push.raw X D.variety f x) = e x) :
    Realization D X H e := by
  let u := e.trans (Residues.geom D H trace).symm
  have hu : ∀ x, Push.raw X D.variety f x = u.toAddMonoidHom x := by
    intro x
    apply (Residues.geom D H trace).injective
    rw [hf]
    exact ((Residues.geom D H trace).apply_symm_apply _).symm
  have := Push.group_of_additive X D.variety f u.toAddMonoidHom hu
  exact { trace := trace, map := f, agrees := hf }

theorem exists_unique_map :
    ∃! f : X.sch ⟶ D.variety.sch, ∀ x, Residues.geom D H c.trace
      (Push.raw X D.variety f x) = e x :=
  ⟨c.map,c.agrees,fun f hf => (ofMap D X H e c.trace f hf).map_unique c⟩

end Realization

end ECPoints.Global.RelativeVariety

#print axioms ECPoints.Global.RelativeVariety.Realization.ofMap
#print axioms ECPoints.Global.RelativeVariety.Realization.exists_unique_map
