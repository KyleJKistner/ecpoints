import MRChecks.Predicate

/-!
# Boxes and faces of an equivariant predicate

H denotes the coordinates set to the anchor. L can be any finite
collection of corners of the box. A single coordinate is enough to
certify measurability of a given corner. The choice can vary with H.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Patch
open Set Filter MeasureTheory MRChecks.Relabel MRChecks.Tags MRChecks.Predicate
open scoped MeasureTheory

variable {ι Ω : Type} [DecidableEq ι]

def corner (x a : Vertex ι) (H : Finset ι) : Vertex ι :=
  fun i => if i ∈ H then a i else x i

def test (E : Family ι Ω) (x a : Vertex ι) (L : Finset (Finset ι)) :=
  {z | ∀ H ∈ L, z ∈ E (corner x a H)}

def all (E : Family ι Ω) (x a : Vertex ι) (D : Finset ι) := test E x a D.powerset

theorem none (x a : Vertex ι) : corner x a ∅ = x := by
  funext i
  simp [corner]

theorem actual (E : Family ι Ω) (x a : Vertex ι) (D : Finset ι) :
    all E x a D ⊆ E x := by
  intro z hz
  simpa [none] using hz ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _))

theorem empty (E : Family ι Ω) (x a : Vertex ι) : all E x a ∅ = E x := by
  ext z
  simp [all,test,none]

theorem next (E : Family ι Ω) (x a : Vertex ι) (D : Finset ι) (i : ι) :
    all E x a (insert i D) =
      all E x a D ∩ all E (Function.update x i (a i)) a D := by
  have identity (H : Finset ι) :
      corner x a (insert i H) = corner (Function.update x i (a i)) a H := by
    funext j
    by_cases e : j = i
    · subst j; simp [corner]
    · simp [corner,e]
  ext z
  constructor
  · intro hz
    constructor
    · intro H hH
      exact hz H (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hH).trans
        (Finset.subset_insert _ _)))
    · intro H hH
      rw [← identity]
      exact hz _ (Finset.mem_powerset.mpr
        (Finset.insert_subset_insert i (Finset.mem_powerset.mp hH)))
  · rintro ⟨l,r⟩ H hH
    have sub := Finset.mem_powerset.mp hH
    by_cases h : i ∈ H
    · have hs : H.erase i ⊆ D := by
        intro j hj
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
        exact (Finset.mem_insert.mp (sub mem)).resolve_left ne
      have zz := r _ (Finset.mem_powerset.mpr hs)
      rwa [← identity,Finset.insert_erase h] at zz
    · exact l H (Finset.mem_powerset.mpr (fun j hj =>
        (Finset.mem_insert.mp (sub hj)).resolve_left (fun e => h (e ▸ hj))))

variable [amb : MeasurableSpace Ω] {C : Tests ι Ω} {μ : Measure Ω}
    {A : Action C μ} {U : Finset (Tag ι)} {E : Family ι Ω}

theorem meas (e : Regular A U E) (x a : Vertex ι) (L : Finset (Finset ι)) :
    MeasurableSet (test E x a L) := by
  have eq : test E x a L = ⋂ H ∈ (L : Set (Finset ι)), E (corner x a H) := by
    ext z
    simp [test]
  rw [eq]
  exact MeasurableSet.biInter (Finset.countable_toSet _) (fun _ _ => e.meas _)

theorem cov (e : Regular A U E) {σ : Perm ι} (hs : Directions σ) (hf : Fixes σ U)
    {x a y b : Vertex ι} {D : Finset ι} (hx : move σ x = y)
    (ha : ∀ i ∈ D, move σ a i = b i) :
    A.act σ ⁻¹' all E x a D =ᵐ[μ] all E y b D := by
  have eq (H : Finset ι) (hH : H ∈ D.powerset) :
      move σ (corner x a H) = corner y b H := by
    funext j
    by_cases hj : j ∈ H
    · simpa only [move,corner,ite_eq_left hj] using ha j (Finset.mem_powerset.mp hH hj)
    · simpa only [move,corner,ite_eq_right hj] using congrFun hx j
  have ev : ∀ᵐ z ∂μ, ∀ H : D.powerset,
      (A.act σ z ∈ E (corner x a H.val)) = (z ∈ E (corner y b H.val)) := by
    apply ae_all_iff.mpr
    intro H
    rw [← eq H H.property]
    exact e.cov σ hs hf _
  filter_upwards [ev] with z hz
  apply propext
  exact ⟨fun f H h => (hz ⟨H,h⟩) ▸ f H h,fun f H h => (hz ⟨H,h⟩).symm ▸ f H h⟩

variable [Fintype ι]

theorem hidden (e : Regular A U E) {x a : Vertex ι} {D : Set ι}
    (aux : ∀ i, (i,x i) ∉ U) (diff : ∀ i, x i ≠ a i)
    (L : Finset (Finset ι)) (ne : L.Nonempty)
    (proper : ∀ H ∈ L, ∃ i ∈ D, i ∈ H) :
    Records.Hidden μ C (info C x D) (test E x a L) := by
  induction L using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty ne)
  | @insert H L _ ih =>
    obtain ⟨i,hi,hH⟩ := proper H (Finset.mem_insert_self _ _)
    have hh := Predicate.hidden e (x := x) (y := corner x a H) hi (aux i)
      (by simpa [corner,hH] using diff i)
    rcases L.eq_empty_or_nonempty with h|h
    · subst L
      rwa [show test E x a (insert H ∅) = E (corner x a H) by ext; simp [test]]
    · rw [show test E x a (insert H L) = E (corner x a H) ∩ test E x a L by
          ext; simp [test]]
      exact .inter _ _ hh (ih h (fun G hG => proper G (Finset.mem_insert_of_mem hG)))

end MRChecks.Patch
#print axioms MRChecks.Patch.hidden
