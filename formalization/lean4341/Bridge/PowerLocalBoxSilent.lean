import Bridge.PowerLocalBoxIntervalsSample
import Bridge.PowerLocalBoxSite

/-!
# First occupied interval of the prescribed silent type

The choice of the position depends only on prescribed widths and inertia
subgroups. The actual prime and generator at that position remain free.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6800
namespace ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame Conditioning
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}
  (X : ℝ) (x : Sample G S Y) (w : Nat.Primes → ℕ) (C : Subgroup G)

/-- Reproduce the prescribed width and inertia at every occupied position. -/
def typeTag (i : ↥(occupied X x)) (q : Nat.Primes) (g : G) : Prop :=
  w q = w (occupant X x i) ∧
    Subgroup.zpowers g = Subgroup.zpowers (Split.value x (occupant X x i))

def silentSites : Finset ℕ :=
  (Intervals.indices X).filter fun i => ∃ q ∈ Split.support x,
    interval X i q ∧ w q = 0 ∧ Subgroup.zpowers (Split.value x q) = C

theorem mem_silentSites {i : ℕ} :
    i ∈ silentSites X x w C ↔ i ∈ Intervals.indices X ∧ ∃ q ∈ Split.support x,
      interval X i q ∧ w q = 0 ∧ Subgroup.zpowers (Split.value x q) = C :=
  Finset.mem_filter

theorem silentSites_subset : silentSites X x w C ⊆ occupied X x := by
  intro i hi
  obtain ⟨h, q, hq, hr, _⟩ := (mem_silentSites X x w C).mp hi
  exact (mem_occupied X x).mpr ⟨h, q, hq, hr⟩

/-- The deterministic good-sample assumptions used to isolate a silent position. -/
structure Silent : Prop where
  large : 1 < X
  separate : noCollision X x
  budget : (x.1.val : ℝ) * (1 + (Real.log X)⁻¹ ^ 2) ^ x.1.val.primeFactors.card ≤ Y
  present : ∃ q ∈ Split.support x, Intervals.selected X q ∧ w q = 0 ∧
    Subgroup.zpowers (Split.value x q) = C

namespace Silent
variable {X x w C} (A : Silent X x w C)

include A in
theorem available : (silentSites X x w C).Nonempty := by
  obtain ⟨q, hq, ⟨i, hi, hr⟩, ht⟩ := A.present
  exact ⟨i, (mem_silentSites X x w C).mpr ⟨hi, q, hq, hr, ht⟩⟩

def first : ↥(occupied X x) :=
  ⟨(silentSites X x w C).min' A.available, silentSites_subset X x w C (Finset.min'_mem _ A.available)⟩

theorem first_mem : A.first.val ∈ silentSites X x w C := Finset.min'_mem _ A.available

theorem first_le {j : ℕ} (hj : j ∈ silentSites X x w C) : A.first.val ≤ j :=
  Finset.min'_le _ _ hj

theorem first_type : w (occupant X x A.first) = 0 ∧
    Subgroup.zpowers (Split.value x (occupant X x A.first)) = C := by
  obtain ⟨_, q, hq, hr, ht⟩ := (mem_silentSites X x w C).mp A.first_mem
  rwa [occupant_eq X x A.separate A.first hq hr]

def box : Data G S Y ↥(occupied X x) :=
  ofSample X x (typeTag X x w) A.large A.separate A.budget

def base : A.box.Config :=
  original X x (typeTag X x w) A.large A.separate A.budget (fun _ => ⟨rfl, rfl⟩)

theorem base_build : A.box.build A.base = x :=
  build_original X x (typeTag X x w) A.large A.separate A.budget (fun _ => ⟨rfl, rfl⟩)

theorem base_pair (i : ↥(occupied X x)) :
    (A.base i).val = (occupant X x i, Split.value x (occupant X x i)) :=
  original_pair X x (typeTag X x w) A.large A.separate A.budget (fun _ => ⟨rfl, rfl⟩) i

abbrev Fiber := A.box.Single A.base A.first

theorem self_fixed : A.box.Fixed A.base A.first x :=
  by simpa only [A.base_build] using A.box.fixed_self A.base A.first

theorem pairs_iff {z : Nat.Primes × G} :
    z ∈ A.box.pairs A.first ↔ interval X A.first.val z.1 ∧
      z.2 ∈ labels G S z.1 ∧ w z.1 = 0 ∧ Subgroup.zpowers z.2 = C := by
  change z ∈ intervalPairs G S X A.first.val (typeTag X x w A.first) ↔ _
  rw [mem_intervalPairs, typeTag, A.first_type.1, A.first_type.2]

theorem sites_fixed {y : Sample G S Y} (hy : A.box.Fits y) :
    silentSites X y w C = silentSites X x w C := by
  have hm := (fits_ofSample X x (typeTag X x w) A.large A.separate A.budget y).mp hy
  ext i
  rw [mem_silentSites, mem_silentSites]
  constructor
  · rintro ⟨hi, q, hq, hr, hw, hc⟩
    have ho : i ∈ occupied X y := (mem_occupied X y).mpr ⟨hi, q, hq, hr⟩
    let j : ↥(occupied X x) := ⟨i, hm.2.2.1 ▸ ho⟩
    obtain ⟨he, hf⟩ := hm.2.2.2.2 j q hq hr
    exact ⟨hi, occupant X x j, (occupant_spec X x j).1, (occupant_spec X x j).2,
      he.symm.trans hw, hf.symm.trans hc⟩
  · rintro ⟨hi, q, hq, hr, hw, hc⟩
    let j : ↥(occupied X x) := ⟨i, (mem_occupied X x).mpr ⟨hi, q, hq, hr⟩⟩
    obtain ⟨r, ⟨hry, hrj⟩, _⟩ := hy.occupied j
    obtain ⟨he, hf⟩ := hm.2.2.2.2 j r hry hrj
    rw [occupant_eq X x A.separate j hq hr] at he hf
    exact ⟨hi, r, hry, hrj, he.trans hw, hf.trans hc⟩

theorem first_fixed (y : A.Fiber) :
    IsLeast (silentSites X y.val w C : Set ℕ) A.first.val := by
  rw [A.sites_fixed y.property.1]
  exact ⟨A.first_mem, fun _ h => A.first_le h⟩

end Silent
end ECPoints.PowerLocal.Box
