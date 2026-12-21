import Bridge.PowerReplacementSilentInterval

/-!
# The ordered list of varying width-two positions

Use every occupied interval of width two with nontrivial image.
The full subgroup is retained even at positions of smaller projected
order. Which assigned labels are effective is left to the later law.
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

namespace Selection
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : Nat.Primes} {d : ℕ}
  [Fintype G] (ℓ : G →* Sampling.Cyclic p (d+1))
  (T : PrimeSet) (X : ℝ) {Y : ℝ} (t : Tame.Sample G ({p} ∪ T) Y)

local notation "Occ" => Box.occupied X t

def chosen :=
  Finset.univ.filter fun j : ↥Occ =>
    width E p (Box.occupant X t j) = 2 ∧
      ℓ (PowerLocal.Split.value t (Box.occupant X t j)) ≠ 1

abbrev size := (chosen E ℓ T X t).card
abbrev Indices := Fin (size E ℓ T X t)
def index (i : Indices E ℓ T X t) : ↥Occ :=
  ((chosen E ℓ T X t).orderIsoOfFin rfl i).val

variable (i : Indices E ℓ T X t)

def prime := Box.occupant X t (index E ℓ T X t i)
def generator := PowerLocal.Split.value t (prime E ℓ T X t i)
def group := Subgroup.zpowers (generator E ℓ T X t i)

theorem index_strict : StrictMono (index E ℓ T X t) :=
  fun _ _ hi => ((chosen E ℓ T X t).orderIsoOfFin rfl).strictMono hi

theorem index_mem : (index E ℓ T X t i).val ∈ Intervals.indices X :=
  Box.occupied_subset X t (index E ℓ T X t i).property

theorem wide : width E p (prime E ℓ T X t i) = 2 :=
  (Finset.mem_filter.mp (((chosen E ℓ T X t).orderIsoOfFin rfl i).property)).2.1

theorem active : ℓ (generator E ℓ T X t i) ≠ 1 :=
  (Finset.mem_filter.mp (((chosen E ℓ T X t).orderIsoOfFin rfl i).property)).2.2

theorem support : prime E ℓ T X t i ∈ PowerLocal.Split.support t :=
  (Box.occupant_spec X t _).1

theorem belongs : prime E ℓ T X t i ∈ region p T X (index E ℓ T X t i).val :=
  (mem_region _ _ _ _ _).mpr ⟨(Box.occupant_spec X t _).2,
    PowerLocal.Split.outside t (support E ℓ T X t i)⟩

theorem divides : Nat.card (group E ℓ T X t i) ∣ (prime E ℓ T X t i).val-1 := by
  have h := PowerLocal.Split.value_label t (support E ℓ T X t i)
  rw [Tame.labels,ite_eq_right (PowerLocal.Split.outside _ (support E ℓ T X t i)),
    tameInertiaElems, Finset.mem_filter] at h
  rw [group,Nat.card_zpowers]
  exact h.2.2


theorem complete (simple : Box.noCollision X t) {j : ℕ} (hj : j ∈ Intervals.indices X)
    {q : Nat.Primes} (hs : q ∈ PowerLocal.Split.support t) (hr : Box.interval X j q)
    (hw : width E p q = 2) (live : ℓ (PowerLocal.Split.value t q) ≠ 1) :
    ∃ i : Indices E ℓ T X t, (index E ℓ T X t i).val = j ∧ prime E ℓ T X t i = q := by
  let k : ↥Occ := ⟨j,(Box.mem_occupied X t).mpr ⟨hj,q,hs,hr⟩⟩
  have hk : Box.occupant X t k = q := Box.occupant_eq X t simple k hs hr
  have hc : k ∈ chosen E ℓ T X t := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by rw [hk]; exact ⟨hw,live⟩⟩
  obtain ⟨l,hl⟩ := ((chosen E ℓ T X t).orderIsoOfFin rfl).surjective ⟨k,hc⟩
  have eq : index E ℓ T X t l = k := congrArg Subtype.val hl
  exact ⟨l,congrArg Subtype.val eq,(congrArg (Box.occupant X t) eq).trans hk⟩

variable {C : Subgroup G} (A : Box.Silent X t (width E p) C)

theorem away : A.first.val ≠ (index E ℓ T X t i).val := by
  intro h
  have ha := A.first_type.1
  rw [show A.first = index E ℓ T X t i from Subtype.ext h] at ha
  exact (by decide : (2:ℕ) ≠ 0) ((wide E ℓ T X t i).symm.trans ha)

end Selection

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Selection.index_strict
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Selection.divides
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Selection.complete
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Selection.away
