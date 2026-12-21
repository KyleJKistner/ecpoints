import Bridge.ProcyclicTiltSlotSeed

/-!
# Every permissible replacement has distinct support and misses the seed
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

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)
local notation "D₂" => Tilt.Record.block p d π E S hp hG hb (X := X) K
local notation "H₂" => Tilt.Record.panel p d π E S hp hG hb (X := X) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "r₃" => reduced S (markedCoordinates p hp hG x.val)
local notation "P₃" => Schedule.place (R₃)
variable (ready : BoxReady X (reduced S (markedCoordinates p hp hG x.val)))
    (b : Assignment p d π E S X K)
local notation "V₀" => Slot.valid p d π E S X K
local notation "W₀" => draw p d π E S hp hG hb K x

include x in
theorem band_index (i : Fin K.m) : K.band i ∈ Intervals.indices X :=
  ((W₀).slot i).1

theorem band_collision (hn : noCollision X (r₃)) (i : Fin K.m) {q : Nat.Primes}
    (hq : q ∈ Split.support (r₃)) (hin : Box.interval X (K.band i) q) :
    q = (P₃) i :=
  (noCollision_iff X (r₃)).mp hn _ ((W₀).slot i).1 q hq _ (covers p d π E S hp hG hb K x i)
    hin ((W₀).slot i).2

theorem band_injective (hn : noCollision X (r₃)) : Function.Injective K.band := by
  intro i j h
  apply (R₃).distinct
  apply band_collision p d π E S hp hG hb K x hn j (covers p d π E S hp hG hb K x i)
  rw [← h]
  exact ((W₀).slot i).2

include ready in
theorem injective : Function.Injective (fun j => (b j).val.1) := by
  intro i j h
  apply band_injective p d π E S hp hG hb K x ready.simple
  refine interval_unique ready.large ((W₀).slot i).1 ((W₀).slot j).1 (V₀ i (b i)).1 ?_
  exact (show (b i).val.1 = (b j).val.1 from h).symm ▸ (V₀ j (b j)).1

include ready in
theorem fresh (i : Fin K.m) : Tame.read K.seed ((b i).val.1) = 1 := by
  let q := (b i).val.1
  change Tame.read K.seed q = 1
  by_cases h : q ∈ Set.range (P₃)
  · obtain ⟨j,hj⟩ := h
    rw [← hj]
    exact seed_clear p d π E S hp hG hb K x j _ (lift_mem _)
  have hs : q ∉ Split.support (r₃) := fun hs =>
    h ⟨i,(band_collision p d π E S hp hG hb K x ready.simple i hs (V₀ i (b i)).1).symm⟩
  have he : Tame.read K.seed q = Tame.read x.val.val.val q :=
    seed_away p d π E S hp hG hb K x q h _ (lift_mem _)
  rw [he,(reads_marked p S hp hG x.val).value _ (V₀ i (b i)).2.1,Split.value_off (r₃) hs]

include ready in
theorem not_retained (i : Fin K.m) : (b i).val.1 ∉ K.fixed := by
  let q := (b i).val.1
  intro h
  have out := (V₀ i (b i)).2.1
  have H := ((Trial.retained_rule p d π E S hp hG hb K x q).mp h).resolve_left out
  have r : MarkedData.ramified q (π.comp x.val.val.val) := H.1.2.1
  have ne : q ≠ p := fun e => out (mem_union_left _ (mem_singleton.mpr e))
  have hr : Tame.read x.val.val.val q ≠ 1 := by
    intro hr
    obtain ⟨g,hg,hn⟩ := r
    have mem : x.val.val.val (North.loc q g) ∈
        (inertia q).map (x.val.val.val.comp (North.loc q)) := ⟨g,hg,rfl⟩
    rw [inertia_eq_zpowers_read p q ne hG _ (marked_lc x.val.val),hr,
      Subgroup.zpowers_one_eq_bot,Subgroup.mem_bot] at mem
    exact hn ((congrArg π mem).trans (map_one π))
  exact hr ((seed_away p d π E S hp hG hb K x q H.2 _ (lift_mem _)).symm.trans
    (fresh p d π E S hp hG hb K x ready b i))

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.band_index
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.band_collision
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.band_injective
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.injective
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.fresh
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.not_retained
