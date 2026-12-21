import Bridge.PowerReplacementSilentUnique
import Bridge.PowerMarkedMultiplicity

/-!
# Distinct selected cells have multiplicity at most one

The index type is finite even if a cell contains many valid
references. Selection can use any deterministic test on references.
Each accepted reference is covered, although the chosen representative
of its cell may differ.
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
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand

namespace Seed
variable [Fintype G] {odd : 3 ≤ p.val} {hG : IsPGroup p.val G} {T : PrimeSet}
  {C : Subgroup G} {X : ℝ} (ℓ : G →* Sampling.Cyclic p (d+1))
  (hb : ∀ q, bad E p q → q ∈ ({p} ∪ T : PrimeSet))
  (expected : ℕ → ℚ) {n : ℕ} (info : InertiaType ℓ C n d)
  (pick : Seed E p odd hG T C X → Prop)

def Cells := {B : Set ↥(MarkedSpace G X) //
  ∃ r : Seed E p odd hG T C X, pick r ∧ r.cell ℓ hb expected info = B}

instance cellsFinite : Fintype (Cells ℓ hb expected info pick) := by
  let : Finite ↥(MarkedSpace G X) :=
    (markedSpace_finite (Patching.marked_kw p odd hG) X).to_subtype
  unfold Cells
  exact Fintype.ofFinite _

def rep (i : Cells ℓ hb expected info pick) : Seed E p odd hG T C X :=
  i.property.choose

theorem accepted (i : Cells ℓ hb expected info pick) :
    pick (rep ℓ hb expected info pick i) := i.property.choose_spec.1

theorem represents (i : Cells ℓ hb expected info pick) :
    (rep ℓ hb expected info pick i).cell ℓ hb expected info = i.val :=
  i.property.choose_spec.2

theorem cap :
    Conditioning.MultiplicityLE (fun i : Cells ℓ hb expected info pick =>
      (rep ℓ hb expected info pick i).cell ℓ hb expected info) 1 := by
  apply Conditioning.unique_multiplicity
  intro φ i j hi hj
  apply Subtype.ext
  rw [← represents ℓ hb expected info pick i,← represents ℓ hb expected info pick j]
  exact unique _ ℓ hb expected info _ φ hi hj

theorem cover_iff (φ : ↥(MarkedSpace G X)) :
    (∃ i : Cells ℓ hb expected info pick, (rep ℓ hb expected info pick i).cell ℓ hb expected info φ) ↔
      ∃ r : Seed E p odd hG T C X, pick r ∧ r.cell ℓ hb expected info φ := by
  refine ⟨fun ⟨i,hi⟩ => ⟨_,accepted ℓ hb expected info pick i,hi⟩,?_⟩
  rintro ⟨r,hr,ha⟩
  let i : Cells ℓ hb expected info pick := ⟨r.cell ℓ hb expected info,r,hr,rfl⟩
  refine ⟨i,?_⟩
  rw [represents]
  exact ha

theorem cover (r : Seed E p odd hG T C X) (hr : pick r) :
    ∃ i : Cells ℓ hb expected info pick,
      (rep ℓ hb expected info pick i).cell ℓ hb expected info r.φ :=
  (cover_iff ℓ hb expected info pick r.φ).mpr ⟨r,hr,r.keep ℓ hb expected info⟩

end Seed
end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.cellsFinite
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.cap
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.cover_iff
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Seed.cover
