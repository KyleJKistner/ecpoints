import Bridge.PowerLocalBox

/-!
# Characterizing the samples in a box

The outside support and its labels are fixed. Each occupied region has
one prime carrying an eligible label, and there are no other primes.
These sample-level conditions specify exactly the image of the product.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 6000
namespace ECPoints.PowerLocal.Box.Data
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}
  {ι : Type} [Fintype ι] (D : Data G S Y ι)

structure Fits (x : Sample G S Y) : Prop where
  fixed : ∀ q ∈ D.U, q ∈ Split.support x ∧ Split.value x q = D.v q
  covered : ∀ q ∈ Split.support x, q ∈ D.U ∨ ∃ i, D.region i q
  occupied : ∀ i, ∃! q, q ∈ Split.support x ∧ D.region i q
  eligible : ∀ i q, q ∈ Split.support x → D.region i q → (q, Split.value x q) ∈ D.pairs i

theorem fits_build (c : D.Config) : D.Fits (D.build c) where
  fixed q h := ⟨by rw [D.support_build]; exact D.fixed_mem c h, D.value_fixed c h⟩
  covered q h := by
    rw [D.support_build, D.mem_sites] at h
    rcases h with hu | ⟨i, rfl⟩
    · exact .inl hu
    · exact .inr ⟨i, D.pick_region c i⟩
  occupied i := by
    refine ⟨D.pick c i, ⟨?_, D.pick_region c i⟩, ?_⟩
    · rw [D.support_build]
      exact D.pick_mem c i
    · exact fun q h => ((D.mem_region_build c h.2).mp h.1).symm
  eligible i q h hr := by
    rw [← (D.mem_region_build c hr).mp h, D.value_pick]
    exact (c i).property

abbrev Fiber := {x : Sample G S Y // D.Fits x}

variable (x : D.Fiber)

/-- The unique prime in position i of a sample satisfying the conditions. -/
def chosen (i : ι) : Nat.Primes := (x.property.occupied i).exists.choose

theorem chosen_spec (i : ι) :
    D.chosen x i ∈ Split.support x.val ∧ D.region i (D.chosen x i) :=
  (x.property.occupied i).exists.choose_spec

theorem chosen_eq {i : ι} {q : Nat.Primes} (h : q ∈ Split.support x.val) (hr : D.region i q) :
    D.chosen x i = q :=
  (x.property.occupied i).unique (D.chosen_spec x i) ⟨h, hr⟩

def read : D.Config := fun i =>
  ⟨(D.chosen x i, Split.value x.val (D.chosen x i)),
    x.property.eligible i _ (D.chosen_spec x i).1 (D.chosen_spec x i).2⟩

theorem read_eq {i : ι} {q : Nat.Primes} (h : q ∈ Split.support x.val) (hr : D.region i q) :
    (D.read x i).val = (q, Split.value x.val q) := by
  change (D.chosen x i, Split.value x.val (D.chosen x i)) = _
  rw [D.chosen_eq x h hr]

theorem sites_read : D.sites (D.read x) = Split.support x.val := by
  ext q
  rw [D.mem_sites]
  constructor
  · rintro (hu | ⟨i, rfl⟩)
    · exact (x.property.fixed q hu).1
    · exact (D.chosen_spec x i).1
  · intro hq
    rcases x.property.covered q hq with hu | ⟨i, hr⟩
    · exact .inl hu
    · exact .inr ⟨i, D.chosen_eq x hq hr⟩

theorem build_read : D.build (D.read x) = x.val := by
  apply Split.ext
  intro q
  by_cases hq : q ∈ Split.support x.val
  · rcases x.property.covered q hq with hu | ⟨i, hr⟩
    · exact (D.value_fixed _ hu).trans (x.property.fixed q hu).2.symm
    · rw [← D.chosen_eq x hq hr]
      exact D.value_pick (D.read x) i
  · have hn : q ∉ Split.support (D.build (D.read x)) := by
      rwa [D.support_build, D.sites_read]
    rw [Split.value_off _ hn, Split.value_off _ hq]

theorem read_build (c : D.Config) : D.read ⟨D.build c, D.fits_build c⟩ = c :=
  D.build_injective (D.build_read _)

theorem mem_range_iff (y : Sample G S Y) : y ∈ Set.range D.build ↔ D.Fits y := by
  constructor
  · rintro ⟨c, rfl⟩
    exact D.fits_build c
  · exact fun h => ⟨D.read ⟨y,h⟩, D.build_read ⟨y,h⟩⟩

/-- The inverse chooses the unique eligible marked prime at each position. -/
def equiv : D.Config ≃ D.Fiber where
  toFun c := ⟨D.build c, D.fits_build c⟩
  invFun := D.read
  left_inv := D.read_build
  right_inv x := Subtype.ext (D.build_read x)

theorem equiv_val (c : D.Config) : (D.equiv c).val = D.build c := rfl

theorem equiv_symm : D.equiv.symm x = D.read x := rfl

theorem card_fiber : Nat.card D.Fiber = ∏ i, (D.pairs i).card := by
  rw [← Nat.card_congr D.equiv, Config, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]

end ECPoints.PowerLocal.Box.Data
