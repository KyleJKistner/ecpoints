import Bridge.TwoDual
import Bridge.CurveLocal

/-!
# Perfect local duality at every finite prime

The coefficient prime p and the local prime q vary independently.
The local identifications with the prime field are arbitrary coordinates.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

namespace ECPoints
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Modularity.Def

def LocalCup.ofField {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (v : Local.FieldBase p q G) : LocalCup.TateTarget p G where
  w := v.w
  lc_w := v.lc_w
  dim := Local.Top.H_line v
  hom {_} _ _ _ {_} lc :=
    ⟨Local.Top.inj_hom v SESUpgrade.assemblyStep lc,Local.Top.sur_hom v SESUpgrade.assemblyStep lc⟩

namespace Curve
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Primitive ResidualRows ScalarRealization ArithDual ArithDual.Audit
open ContinuousFibre Module
open scoped Topology ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (b : Coordinates p)
local notation "k" => ZMod p

def atPrime : Local.FieldBase p q (GLoc q) := ⟨localBase q⟩

theorem local_cycl_at (g : GLoc q) :
    cycl p (loc q g) = Local.FieldBase.cyc p q g :=
  Arith.Local.cyclotomicCharacter_eq p (via q) (MulSemiringAction.toRingAut _ _ (loc q g))
    (MulSemiringAction.toRingAut _ _ g) (via_loc q g)

theorem scalar_at (g : GLoc q) : localScalar p q g = ((atPrime p q).w g).val := by
  change PadicInt.toZMod (cycl p (loc q g)).val =
    PadicInt.toZMod (Local.FieldBase.cyc p q g).val
  rw [local_cycl_at]

theorem cup_at : Function.Injective (localPairing E p q b) :=
  LocalCup.injective (LocalCup.ofField (atPrime p q)) (duality p b) (local_lc E p q)
    (scalar_conditions p q) (volume_sim E p q b) (fun _ _ => rfl) (scalar_at p q)

theorem finite_at : Finite (classesAt E p q) := by
  have : Finite (placeCycles (localRep E p q) (𝓝)) := by
    rw [LocalCup.cycles_eq]
    exact Local.Top.finiteZ (atPrime p q)
      ((IsLocallyConstant.iff_eventually_eq _).mpr (local_lc E p q))
  exact Finite.of_surjective _ (placeBoundaries (localRep E p q) (𝓝)).mkQ_surjective

def localLine : scalarAt p q ≃ₗ[k] k :=
  LocalCup.coordinate (LocalCup.ofField (atPrime p q)) (scalar_conditions p q) (scalar_at p q)

def perfectAt (I : scalarAt p q →ₗ[k] k) (hi : Function.Injective I) :
    classesAt E p q ≃ₗ[k] Module.Dual k (classesAt E p q) :=
  perfectOf E p q b (finite_at E p q) (cup_at E p q b) I hi

theorem cross_at (I : scalarAt p q →ₗ[k] k) (hi : Function.Injective I)
    (P : Positive (localRep E p q) (𝓝))
    (d : Basis (Fin (finrank k (Pos P))) k (Pos P)) :
    Cross (local_lc E p q) (scalar_conditions p q) (volume_sim E p q b) I P d :=
  crossOf E p q b (finite_at E p q) (cup_at E p q b) I hi P d

end Curve
end ECPoints

#print axioms ECPoints.Curve.local_cycl_at
#print axioms ECPoints.Curve.cup_at
#print axioms ECPoints.Curve.finite_at
#print axioms ECPoints.Curve.localLine
#print axioms ECPoints.Curve.perfectAt
#print axioms ECPoints.Curve.cross_at
