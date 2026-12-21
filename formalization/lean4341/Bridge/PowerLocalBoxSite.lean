import Bridge.PowerLocalBoxConditional

/-!
# Varying one occupied position

Fix all marked primes except position i. The resulting conditional sample
is exactly the finite type of eligible pairs at i.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6400
namespace ECPoints.PowerLocal.Box.Data
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame Conditioning
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}
  {ι : Type} [Fintype ι] (D : Data G S Y ι) (c : D.Config) (i : ι)

def Fixed (x : Sample G S Y) : Prop :=
  D.Fits x ∧ ∀ j, j ≠ i →
    D.pick c j ∈ Split.support x ∧ Split.value x (D.pick c j) = D.mark c j

abbrev Single := {x : Sample G S Y // D.Fixed c i x}

theorem fixed_self : D.Fixed c i (D.build c) :=
  ⟨D.fits_build c, fun j _ => ⟨by rw [D.support_build]; exact D.pick_mem c j, D.value_pick c j⟩⟩

def paired (x : D.Single c i) : D.Fiber := ⟨x.val, x.property.1⟩

def atSite (x : D.Single c i) : ↥(D.pairs i) := D.read (D.paired c i x) i

theorem atSite_eq (x : D.Single c i) {q : Nat.Primes}
    (hq : q ∈ Split.support x.val) (hr : D.region i q) :
    (D.atSite c i x).val = (q, Split.value x.val q) :=
  D.read_eq (D.paired c i x) hq hr

theorem read_other (x : D.Single c i) {j : ι} (hj : j ≠ i) :
    D.read (D.paired c i x) j = c j := by
  obtain ⟨hq, he⟩ := x.property.2 j hj
  apply Subtype.ext
  rw [D.read_eq (D.paired c i x) hq (D.pick_region c j)]
  change (D.pick c j, Split.value x.val (D.pick c j)) = _
  rw [he]
  rfl

theorem fixed_update (z : ↥(D.pairs i)) :
    D.Fixed c i (D.build (Function.update c i z)) := by
  refine ⟨D.fits_build _, fun j hj => ?_⟩
  have hq : D.pick (Function.update c i z) j = D.pick c j := by
    rw [pick, Function.update_of_ne hj]
    rfl
  have hg : D.mark (Function.update c i z) j = D.mark c j := by
    rw [mark, Function.update_of_ne hj]
    rfl
  rw [← hq, D.value_pick, D.support_build]
  exact ⟨D.pick_mem _ _, hg⟩

theorem update_atSite (x : D.Single c i) :
    Function.update c i (D.atSite c i x) = D.read (D.paired c i x) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne h, D.read_other c i x h]

def singleEquiv : ↥(D.pairs i) ≃ D.Single c i where
  toFun z := ⟨D.build (Function.update c i z), D.fixed_update c i z⟩
  invFun := D.atSite c i
  left_inv z := by
    change D.read ⟨D.build (Function.update c i z), D.fits_build _⟩ i = z
    rw [D.read_build, Function.update_self]
  right_inv x := by
    apply Subtype.ext
    change D.build (Function.update c i (D.atSite c i x)) = x.val
    rw [D.update_atSite, D.build_read]
    rfl

theorem single_uniform (P : ↥(D.pairs i) → Prop) :
    prob (fun x : D.Single c i => P (D.atSite c i x)) = prob P :=
  prob_equiv (D.singleEquiv c i).symm P

theorem single_conditional (R : Sample G S Y → Prop) :
    prob (fun x => D.Fixed c i x ∧ R x) / prob (D.Fixed c i) =
      prob (fun z : ↥(D.pairs i) => R (D.build (Function.update c i z))) := by
  rw [prob_ratio, ← prob_equiv (D.singleEquiv c i)]
  rfl

/-- Any prime property disjoint from the admissible choices at the
varying position sees an unchanged label function. -/
theorem value_fixed_test (x : D.Single c i) (P : Nat.Primes → Prop)
    (hi : ∀ z ∈ D.pairs i, ¬ P z.1) {q : Nat.Primes} (hp : P q) :
    Split.value x.val q = Split.value (D.build c) q := by
  by_cases hq : q ∈ Split.support x.val
  · rcases x.property.1.covered q hq with hu | ⟨j, hr⟩
    · exact (x.property.1.fixed q hu).2.trans (D.value_fixed c hu).symm
    · have hj : j ≠ i := by
        rintro rfl
        exact hi _ (x.property.1.eligible _ q hq hr) hp
      obtain ⟨hm, hg⟩ := x.property.2 j hj
      have he := (x.property.1.occupied j).unique ⟨hq, hr⟩ ⟨hm, D.pick_region c j⟩
      rw [he, hg, D.value_pick]
  · have hn : q ∉ Split.support (D.build c) := by
      rw [D.support_build, D.mem_sites]
      rintro (hu | ⟨j, rfl⟩)
      · exact hq (x.property.1.fixed q hu).1
      · have hj : j ≠ i := by
          rintro rfl
          exact hi _ (c j).property hp
        exact hq (x.property.2 j hj).1
    rw [Split.value_off _ hq, Split.value_off _ hn]

end ECPoints.PowerLocal.Box.Data
