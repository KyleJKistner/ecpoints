import Bridge.PowerReplacementEndpoints
import Bridge.PowerReplacementSilentFamily
import Bridge.PowerReplacementSilentPaid

/-!
# Vanishing uncovered mass on the coprime branch

For all sufficiently large X every good draw defines its own accepted
reference. Thus the uncovered good set is empty. Distinct accepted
cells have multiplicity at most one.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
open Positions Selmer.Support
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
open ECPoints.Conductor.Primitive
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
namespace ConductorBands.SilentBand.Seed
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d n : ℕ}
  {G : Type} [CommGroup G] [Fintype G] {T : PrimeSet} {C : Subgroup G}
  {U : Type*} {good : ℕ → Prop}
  (ℓ : G →* Sampling.Cyclic p (d+1))
  (hb : ∀ q, bad E p q → q ∈ ({p} ∪ T : PrimeSet))
  (info : InertiaType ℓ C n d)
  (F : BadFields U good) (cut : ℝ → ℕ)
  (odd : 3 ≤ p.val) (hG : IsPGroup p.val G)

include hb info in
theorem placement (hi : (residual E p).IsIrreducible)
    (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range)
    {c K : ℝ} (hc : 0 < c) (hc' : c ≤ 1 / 2) (hK : 0 ≤ K)
    (est : ∀ᶠ X : ℝ in atTop,
      Split.EndpointEstimates F (cut X) T X E p (Nat.card G) c K) :
    ∃ δ : ℝ, 0 < δ ∧ Placement E p d odd hG ℓ F cut T C 1 δ := by
  obtain ⟨δ,hδ,payment⟩ := eventually_fits ℓ hb info hi hd odd hG
  refine ⟨δ,hδ,?_⟩
  intro η he
  have bounds := Split.through_of_endpoints F T E p (Nat.card G) cut hc hc' hK
  filter_upwards [payment,bounds,est] with X hp hh ht
  let e := Split.main X
  let A := selected ℓ hb e info F cut odd hG X
  refine ⟨A,fully_placed ℓ hb e info F cut odd hG X,?_⟩
  have empty : IsEmpty (Subtype (A.gap hG T C δ)) := by
    constructor
    rintro ⟨φ,hφ,hmiss⟩
    let r : Seed E p odd hG T C X := ⟨φ,GoodSample.silent E p T odd hG d ℓ hφ⟩
    apply hmiss
    apply covered ℓ hb e info F cut r
    refine ⟨?_,hp r hφ e⟩
    apply Live.tests F (cut X) ({p} ∪ T) (r.live ℓ hb e info) (r.anchored ℓ hb e info)
    intro i
    apply hh ht _ (Selection.index_mem E ℓ T X r.t i) ((r.data ℓ hb e).h i)
    rw [← ((r.data ℓ hb e).info i).order]
    exact Nat.card_le_card_of_injective _ ((r.data ℓ hb e).sub i).subtype_injective
  unfold Conditioning.prob
  rw [Nat.card_of_isEmpty,Nat.cast_zero,zero_div]
  exact he

end ConductorBands.SilentBand.Seed
end ECPoints.PowerLocal.Replacement
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.placement
