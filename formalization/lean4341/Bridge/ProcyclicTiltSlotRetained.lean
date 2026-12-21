import Bridge.ProcyclicTiltSlotPlacement

/-!
# The retained exterior is a function of the seed
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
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
    {X : ℝ}

variable (φ : ↥(MarkedSpace G X)) (K : Key G p d)
local notation "Q₂" => Site.selected p d π E S hp hG φ
local notation "J₂" => activeSites E p S hp hG d π φ
local notation "L₂" => slots p d π E S hp hG hb φ
local notation "A₂" => arrange p d π E S hp hG hb φ
local notation "B₂" => Tilt.Record.retained p d π E S hp hG φ
local notation "K₂" => readKey p d π E S hp hG hb φ

include hb in
theorem retained_seed {m : ℕ} (L : Tilt.Record.Slots p m)
    (full : Set.range L.prime = (↑(Q₂) : Set Nat.Primes)) (q : Nat.Primes) :
    q ∈ (B₂) ↔ q ∈ ({p} ∪ S : PrimeSet) ∨
      q ∈ MarkedData.active E p (π.comp (L.base hG φ.val)) := by
  rw [retained_iff p d π E S hp hG hb φ q,← show q ∈ Set.range L.prime ↔ q ∈ (Q₂) from by rw [full,mem_coe]]
  apply or_congr Iff.rfl
  by_cases h : q ∈ Set.range L.prime
  · obtain ⟨i,rfl⟩ := h
    refine ⟨fun u => False.elim (u.2 ⟨i,rfl⟩), fun u => ?_⟩
    obtain ⟨g,hg,hn⟩ := u.2.1
    exact False.elim (hn (by rw [MonoidHom.comp_apply,MonoidHom.comp_apply,
      L.old_clear hG φ.val i g hg,map_one]))
  have hr : MarkedData.ramified q (π.comp (L.base hG φ.val)) ↔
      MarkedData.ramified q (π.comp φ.val.val) := by
    apply exists_congr
    intro g
    apply and_congr_right
    intro hg
    simp only [MonoidHom.comp_apply,L.elsewhere hG φ.val h g hg]
  simp only [MarkedData.active,Set.mem_ofPred_eq,h,not_false_eq_true,and_true,hr]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.retained_seed
