import Bridge.HaarFiniteReinsert

/-!
# Exact preservation of surjectivity for prescribed inertia cells

The tame labels may change generators and the primes at each position
may move within their intervals. What matters for the global image is the subgroup at
each position. Retaining those subgroups suffices for every draw.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Function Filter
open scoped Classical Topology

open ECPoints.PowerLocal.Box

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet}
  {X Y : ℝ} {p : Nat.Primes} {n : ℕ}


theorem match_inertia (X : ℝ) (x y : Sample G S Y) (w : Nat.Primes → ℕ)
    (hn : noCollision X x) (hm : matched X x (typeTag X x w) y)
    {q : Nat.Primes} (hq : q ∈ Split.support x) :
    ∃ r ∈ Split.support y, Subgroup.zpowers (Split.value x q) =
      Subgroup.zpowers (Split.value y r) := by
  by_cases hs : Intervals.selected X q
  · obtain ⟨i,hi,hq'⟩ := hs
    let j : ↥(occupied X x) := ⟨i,(mem_occupied X x).mpr ⟨hi,q,hq,hq'⟩⟩
    have hj : i ∈ occupied X y := by rw [hm.2.2.1]; exact j.property
    obtain ⟨r,hr,hr'⟩ := ((mem_occupied X y).mp hj).2
    have e := (hm.2.2.2.2 j r hr hr').2
    rw [occupant_eq X x hn j hq hq'] at e
    exact ⟨r,hr,e.symm⟩
  · have he := (mem_outside X x).mpr ⟨hq,hs⟩
    have hu : q ∈ outside X y := by rwa [hm.1]
    exact ⟨q,((mem_outside X y).mp hu).1,congrArg Subgroup.zpowers (hm.2.1 q he).symm⟩

theorem read_in_range (p : Nat.Primes) (hG : IsPGroup p.val G)
    (f : GQ →* G) (hlc : IsLocallyConstant f)
    {q : Nat.Primes} (hq : q ≠ p) :
    Subgroup.zpowers (read f q) ≤ f.range := by
  rw [← inertia_eq_zpowers_read p q hq hG f hlc]
  rintro _ ⟨i,_,rfl⟩
  exact ⟨loc q i,rfl⟩

variable (T : PrimeSet) (a : Coordinates p n G X)
    (y : Sample G ({p} ∪ T) (adjusted T a)) (w : Nat.Primes → ℕ)

theorem match_range (hG : IsPGroup p.val G)
    (hn : noCollision X (reduced T a))
    (hm : matched X (reduced T a) (typeTag X (reduced T a) w) y) :
    (realize a).val.range ≤ (redrawn T a y).val.range := by
  rw [InertiaGeneration.range_eq _ (realize a).property.1]
  refine iSup_le fun q => ?_
  by_cases hp : q = p
  · subst q
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨loc p i,redrawn_wild T a y i hi⟩
  rw [inertia_eq_zpowers_read p q hp hG _ (realize a).property.1]
  by_cases ht : q ∈ T
  · rw [← redrawn_excluded T a y ht hp]
    exact read_in_range p hG _ (redrawn T a y).property.1 hp
  have hout : q ∉ ({p} ∪ T : PrimeSet) := by simp [hp,ht]
  rw [← reduced_read T a hout]
  by_cases hq : q ∈ Split.support (reduced T a)
  · obtain ⟨r,hr,e⟩ := match_inertia X (reduced T a) y w hn hm hq
    have hr' := Split.outside y hr
    have hrp : r ≠ p := fun he => hr' (Finset.mem_union_left _ (Finset.mem_singleton.mpr he))
    rw [e,← (redrawn_reads T a y).value r hr']
    exact read_in_range p hG _ (redrawn T a y).property.1 hrp
  · rw [Split.value_off (reduced T a) hq]
    simp

theorem match_onto (hG : IsPGroup p.val G)
    (hn : noCollision X (reduced T a))
    (hm : matched X (reduced T a) (typeTag X (reduced T a) w) y)
    (h : onto (realize a)) : onto (redrawn T a y) := by
  intro g
  obtain ⟨z,hz⟩ := h g
  exact match_range T a y w hG hn hm (show g ∈ (realize a).val.range from ⟨z,hz⟩)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.match_inertia
#print axioms ECPoints.Conductor.HaarFinite.Tame.match_range
#print axioms ECPoints.Conductor.HaarFinite.Tame.match_onto
