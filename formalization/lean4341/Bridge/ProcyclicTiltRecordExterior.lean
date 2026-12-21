import Bridge.ProcyclicTiltRecordSlots

/-!
# Which primes need evaluation labels in the original record
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000

variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ} (φ : ↥(MarkedSpace G X))

local notation "Q₂" => Site.selected p d π E S hp hG φ
local notation "J₂" => activeSites E p S hp hG d π φ
local notation "w₂" => Pivot.degree p d π ∘ inertiaType φ.val

local notation "L₂" => slots p d π E S hp hG hb φ

local notation "A₂" => arrange p d π E S hp hG hb φ

def retained : PrimeSet := ({p} ∪ S : PrimeSet) ∪ ((J₂) \ (Q₂))

local notation "B₂" => retained p d π E S hp hG φ

include hb in
theorem retained_iff (q : Nat.Primes) :
    q ∈ (B₂) ↔ q ∈ ({p} ∪ S : PrimeSet) ∨
      (q ∈ MarkedData.active E p (π.comp φ.val.val) ∧ q ∉ (Q₂)) := by
  have e : q ∈ (J₂) ↔ q ∈ MarkedData.active E p (π.comp φ.val.val) ∧
      q ∉ ({p} ∪ S : PrimeSet) := by
    rw [← mem_coe,← active_candidates E p S hp hG d π hb φ]
    rfl
  constructor
  · intro h
    exact (mem_union.mp h).imp_right fun z =>
      ⟨(e.mp (Finset.mem_sdiff.mp z).1).1,(Finset.mem_sdiff.mp z).2⟩
  · by_cases h : q ∈ ({p} ∪ S : PrimeSet)
    · exact fun _ => mem_union_left _ h
    intro z
    obtain ⟨ha,hn⟩ := z.resolve_left h
    exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨e.mpr ⟨ha,h⟩,hn⟩)

theorem selection : (A₂).Selection E (↑(B₂)) where
  old q old := mem_union_left _ (hb q old)
  fixed q act := by
    obtain ⟨out,ram⟩ := (L₂).seed_sub hG φ.val d π (sorted p d π E S hp hG hb φ) act.2.1
    rw [range_slots] at out
    exact (retained_iff p d π E S hp hG hb φ q).mpr (.inr ⟨⟨act.1,ram,act.2.2⟩,out⟩)
  outside i := by
    intro h
    rcases mem_union.mp h with inside|other
    · exact (member p d π E S hp hG hb φ i).1 inside
    · apply (Finset.mem_sdiff.mp other).2
      rw [← mem_coe,← range_slots p d π E S hp hG hb φ]
      exact ⟨i,rfl⟩
  narrow i := (member p d π E S hp hG hb φ i).2.1.2
  positive i := (Pivot.degree_pos_iff p d π _).mpr
    ((Margin.mem_active π).mp (member p d π E S hp hG hb φ i).2.2).2

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.retained_iff
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record.selection
