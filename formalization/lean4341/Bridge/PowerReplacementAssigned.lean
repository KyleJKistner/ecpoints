import Bridge.PowerReplacementSites

/-!
# Identification with the assigned characters at actual places

The seed includes every selected factor and its inertia direction.
Place the supplied values at all selected primes and at I, with
the remaining values inherited unchanged from the base assignment.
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

theorem Batch.rawLabel_off (B : Batch E p d m) (z : Fin m → Sampling.Cyclic p (d+1))
    {v : Nat.Primes} (h : v ∈ B.base.kept) (hv : v ∈ B.kept) :
    (B.relabel z).label ⟨v,hv⟩ = B.base.label ⟨v,h⟩ := by
  simpa only [Batch.relabel,Batch.rawLabel,dite_eq_right (B.outside h),Batch.assignment]
    using B.label_off h hv

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation) (I : Finset Nat.Primes)

abbrev Values (c : A.Core) := Inputs p d (A.sites I c)
abbrev Marked := Σ c : A.Core, A.Values I c

def atSites (c : A.Core) (z : A.Values I c) : Assignment E p d :=
  (A.skeleton D c).assignment.vary (A.sites I c) z

theorem atSites_seed (c : A.Core) (z : A.Values I c) :
    (A.atSites D I c z).seed = (A.skeleton D c).seed := rfl

theorem atSites_value (c : A.Core) (z : A.Values I c) {v : Nat.Primes}
    (hv : v ∈ (A.atSites D I c z).kept) (hz : v ∈ A.sites I c) :
    (A.atSites D I c z).label ⟨v,hv⟩ = z ⟨v,hz⟩ := by
  unfold atSites
  simp only [Assignment.vary,dite_eq_left hz]

theorem atSites_old (c : A.Core) (z : A.Values I c) {v : Nat.Primes}
    (hv : v ∈ (A.atSites D I c z).kept) (h : v ∈ A.base.kept) (hn : v ∉ I) :
    (A.atSites D I c z).label ⟨v,hv⟩ = A.base.label ⟨v,h⟩ := by
  have no : v ∉ A.sites I c := fun e =>
    ((A.mem_sites I c v).mp e).elim hn ((A.skeleton D c).outside h)
  unfold atSites
  simp only [Assignment.vary,dite_eq_right no]
  exact (A.skeleton D c).label_off h hv

variable (hI : I ⊆ A.base.kept)

def toSurvey (hI : I ⊆ A.base.kept) : A.Marked I ≃ A.Survey I :=
  A.rearrange I (A.Values I) (A.packetAt I hI)

theorem identify (c : A.Core) (z : A.Values I c) :
    A.assemble D I (A.toSurvey I hI ⟨c,z⟩) = A.atSites D I c z := by
  let x := A.toSurvey I hI ⟨c,z⟩
  let J := A.changeBase I x.2
  let b := J.fullBatch D x.1
  have eq : (A.assemble D I x).label = (A.atSites D I c z).label := by
    funext v
    obtain ⟨v,hv⟩ := v
    by_cases hs : v ∈ Set.range (A.place c)
    · obtain ⟨i,rfl⟩ := hs
      exact (b.label_raw (J.labels x.1) i hv).trans
        (A.atSites_value D I c z hv (A.selected_mem I c i)).symm
    · have h : v ∈ A.base.kept := ((A.skeleton D c).mem_kept v).mp hv |>.resolve_right hs
      refine (b.rawLabel_off (J.labels x.1) h hv).trans ?_
      change (A.base.vary I x.2).label ⟨v,h⟩ = _
      by_cases hi : v ∈ I
      · refine Eq.trans ?_ (A.atSites_value D I c z hv (A.includes I c hi)).symm
        simp only [Assignment.vary,dite_eq_left hi]
        rfl
      · refine Eq.trans ?_ (A.atSites_old D I c z hv h hi).symm
        simp only [Assignment.vary,dite_eq_right hi]
  exact congrArg (fun l => { (A.skeleton D c).assignment with label := l }) eq

def markedWeight := A.inputWeight (A.Values I)

def markedRank (x : A.Marked I) := (A.atSites D I x.1 x.2).rank

include hI in
theorem marked_mass (r : ℕ) :
    mass (A.markedWeight I) (fun x => r ≤ A.markedRank D I x) =
      mass (A.law I) (fun y => r ≤ A.profileRank D I y) := by
  rw [← A.rearrange_rank D I (A.Values I) (A.packetAt I hI) r]
  change _ = mass (A.markedWeight I) (fun x => r ≤ A.profileRank D I (A.toSurvey I hI x))
  have he (x : A.Marked I) : A.profileRank D I (A.toSurvey I hI x) = A.markedRank D I x :=
    congrArg Assignment.rank (A.identify D I hI x.1 x.2)
  simp only [he]

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.identify
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.marked_mass
