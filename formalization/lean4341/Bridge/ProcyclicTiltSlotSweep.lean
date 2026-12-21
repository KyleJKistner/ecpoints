import Bridge.ProcyclicTiltSlotRetained

/-!
# Recovery of the entire selected set and the entire exterior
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
local notation "N₄" => kwConductor (IntermediateField.fixedField K.seed.ker)

local notation "a₃" => assignment p d π E S hp hG hb K x
local notation "F₃" => Slot.factor p d π E S X K
local notation "D₀" => ECPoints.PowerLocal.Replacement.Orientation.conductor


local notation "φ₄" => assembled p d π E S K b
local notation "y₄" => redraw p d π E S hp hG hb K x ready b
local notation "L₄" => placement p d π E S hp hG hb K x ready b

include x in
theorem retained_origin (q : Nat.Primes) :
    q ∈ K.fixed ↔ q ∈ ({p} ∪ S : PrimeSet) ∨
      q ∈ MarkedData.active E p (π.comp K.seed) := by
  obtain ⟨u,hu⟩ := x
  have e : readKey p d π E S hp hG hb u = K := (mem_filter.mp hu).2
  subst K
  exact retained_seed p d π E S hp hG hb u (slots p d π E S hp hG hb u)
    (range_slots p d π E S hp hG hb u) q

theorem appeared (i : Fin K.m) :
    (L₄).prime i ∈ Site.selected p d π E S hp hG (y₄) := by
  apply (Site.mem_selected p d π E S hp hG hb (y₄) _).mpr
  rw [mark_subgroup]
  have h := V₀ i (b i)
  exact ⟨h.2.1,⟨⟨_,((W₀).slot i).1,h.1⟩,h.2.2.2.2.1⟩,Trial.slot_active p d π E S hp hG hb K x i⟩

theorem sweep :
    Set.range (L₄).prime = (↑(Site.selected p d π E S hp hG (y₄)) : Set Nat.Primes) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    exact appeared p d π E S hp hG hb K x ready b i
  intro q hq
  by_contra out
  obtain ⟨hs,hw,ha⟩ := (Site.mem_selected p d π E S hp hG hb (y₄) q).mp hq
  have ne : q ≠ p := fun e => hs (mem_union_left _ (mem_singleton.mpr e))
  rw [image_read p hG _ q ne] at ha
  have he : Tame.read (y₄).val.val q = Tame.read K.seed q :=
    read_other p d π E S K b q out
  rw [he] at ha
  have hn : q ∉ Set.range (P₃) := by
    rintro ⟨i,rfl⟩
    have hz : Tame.read K.seed ((P₃) i) = 1 :=
      seed_clear p d π E S hp hG hb K x i _ (lift_mem _)
    exact ((Margin.mem_active π).mp ha).2 (by rw [hz,Subgroup.zpowers_one_eq_bot,Subgroup.map_bot])
  apply hn
  change q ∈ Set.range (W₀).schedule.place
  rw [(W₀).sweep,mem_coe]
  apply (Site.mem_selected p d π E S hp hG hb x.val q).mpr
  rw [image_read p hG _ q ne]
  have ee : Tame.read K.seed q = Tame.read x.val.val.val q :=
    seed_away p d π E S hp hG hb K x q hn _ (lift_mem _)
  rw [← ee]
  exact ⟨hs,hw,ha⟩

theorem exterior :
    K.fixed = Tilt.Record.retained p d π E S hp hG (y₄) := by
  ext q
  rw [retained_origin p d π E S hp hG hb K x,
    retained_seed p d π E S hp hG hb (y₄) (L₄) (sweep p d π E S hp hG hb K x ready b),mark_seed]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.retained_origin
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.appeared
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.sweep
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.exterior
