import Bridge.ProcyclicPowerRealizeRaw
import Bridge.Statement

/-!
# Precise sufficient hypotheses for the supplied cyclotomic twist data

The input structure alone imposes no root-action axiom. The extra
conditions below are a morphism inducing the given labels and the action
of the root by precomposition with inverse geometric rotation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 230000

namespace ECPoints.Global.RelativeVariety.StatementComparison

open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Curve CategoryTheory
open ECPoints.Global.CyclotomicVariety
open scoped MonObj Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
  {χ : GQ →* Multiplicative (ZMod (p.val ^ (k+1)))}
  (D : Model E p k (Residues.decode p k χ)) (U : CyclotomicTwistData E p k χ)
local notation "Qb" => AlgebraicClosure ℚ
local notation "K" => Coef.standard p.val k
local notation "J" => CycloRing p k

def Realizes (f : U.abVar.sch ⟶ D.variety.sch) : Prop :=
  ∀ x, Residues.geom D (twistGeomSubgroup E p k) (fun _ => Iff.rfl)
    (Push.raw U.abVar D.variety f x) = U.geomEquiv x

variable {D U} {f : U.abVar.sch ⟶ D.variety.sch} (hf : Realizes D U f)

def realization (hf : Realizes D U f) :
    Realization D U.abVar (twistGeomSubgroup E p k) U.geomEquiv :=
  Realization.ofMap D U.abVar (twistGeomSubgroup E p k) U.geomEquiv
    (fun _ => Iff.rfl) f hf

include hf in
theorem isIso : IsIso f := Push.iso_of_point _ _ (realization hf).map (realization hf).bijective


def RootAction (hf : Realizes D U f) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  letI := U.dualMod
  ∀ (v : U.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) (x : U.abVar.SelInf ℚ p.val),
    ((K).C.u • v) x = v (Push.limit U.abVar U.abVar (realization hf).deck.inv ℚ p.val x)

def dualLinear (odd : 3 ≤ p.val) (hc : RootAction hf) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI := U.dualMod
    letI := D.dualModule (K) odd
    (U.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) ≃ₗ[J]
      (D.variety.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (realization hf).dualLinear (K) odd U.dualMod hc

theorem canonical_iff (odd : 3 ≤ p.val) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    RootAction hf ↔ U.dualMod = (realization hf).canonical (K) odd := by
  let : Fact p.val.Prime := ⟨p.property⟩
  change (realization hf).Compatible (K) U.dualMod ↔ _
  refine ⟨(realization hf).unique (K) odd U.dualMod, fun h => ?_⟩
  rw [h]
  exact (realization hf).canonical_root (K) odd

end ECPoints.Global.RelativeVariety.StatementComparison

#print axioms ECPoints.Global.RelativeVariety.StatementComparison.isIso
#print axioms ECPoints.Global.RelativeVariety.StatementComparison.dualLinear
#print axioms ECPoints.Global.RelativeVariety.StatementComparison.canonical_iff
