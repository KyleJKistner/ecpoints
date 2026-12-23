import MRChecks.Patch
import MRChecks.TwoTags

/-!
# From within-direction symmetries to the recurrence of full boxes

No positivity, product structure or conditional independence of the
limiting law is imposed on the event in this construction.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Duplicate
open Set Filter MeasureTheory MRChecks.Relabel MRChecks.Tags MRChecks.Predicate
open MRChecks.Patch MRChecks.Recurrence
open scoped MeasureTheory

variable {Ω : Type} [amb : MeasurableSpace Ω] (μ : Measure Ω)

def Chain (S T : Set Ω) :=
  ∃ (d : ℕ) (W : ℕ → Set Ω), W 0 = S ∧ W d = T ∧
    ∀ j < d, repeatable μ (W j) (W (j+1))

theorem append {S T V : Set Ω} (first : Chain μ S T) (more : repeatable μ T V) :
    Chain μ S V := by
  obtain ⟨n,W,start,last,h⟩ := first
  refine ⟨n+1,fun j => if j ≤ n then W j else V,by simpa,by simp,?_⟩
  intro j hj
  by_cases eq : j = n
  · subst j
    simpa [last] using more
  · have earlier : j < n := by omega
    simp only [ite_eq_left earlier.le,ite_eq_left (Nat.succ_le_iff.mpr earlier)]
    exact h _ earlier

variable {μ} {ι : Type} [DecidableEq ι] {C : Tests ι Ω}
    {A : Action C μ} {U : Finset (Tag ι)} {E : Family ι Ω} {x a : Vertex ι}

theorem twice (e : Regular A U E) {D : Finset ι} {i : ι} (hi : i ∉ D)
    (hx : (i,x i) ∉ U) (ha : (i,a i) ∉ U) (different : x i ≠ a i) :
    repeatable μ (Patch.all E x a D) (Patch.all E x a (insert i D)) := by
  let y := fun j => Function.update x i (TwoTags.fresh U x a i j)
  let G := fun j => Patch.all E (y j) a D
  have pair (j l : ℕ) (ne : j ≠ l) :
      μ (G j) = μ (Patch.all E x a D) ∧
      μ (G j ∩ G l) = μ (Patch.all E x a (insert i D)) := by
    obtain ⟨σ,hs,fix,away,one,two⟩ := TwoTags.move_pair U x a i hx ha different j l ne
    have old : ∀ t ∈ D, move σ a t = a t :=
      fun t ht => away _ _ (fun e => hi (e ▸ ht))
    have e₁ : A.act σ ⁻¹' Patch.all E x a D =ᵐ[μ] G j :=
      Patch.cov e hs fix one old
    have e₂ : A.act σ ⁻¹' Patch.all E (Function.update x i (a i)) a D =ᵐ[μ] G l :=
      Patch.cov e hs fix two old
    have both : A.act σ ⁻¹' Patch.all E x a (insert i D) =ᵐ[μ] G j ∩ G l := by
      rw [Patch.next,preimage_inter]
      filter_upwards [e₁,e₂] with z h₁ h₂
      exact congrArg₂ And h₁ h₂
    rw [← measure_congr e₁,← measure_congr both]
    exact ⟨(A.pres _ hs).measure_preimage (Patch.meas e _ _ _).nullMeasurableSet,
      (A.pres _ hs).measure_preimage (Patch.meas e _ _ _).nullMeasurableSet⟩
  exact ⟨G,fun j => (Patch.meas e (y j) a D.powerset).nullMeasurableSet,
    fun j => (pair j (j+1) (Nat.ne_of_lt (Nat.lt_succ_self _))).1,
    fun j l h => (pair j l h).2⟩

theorem full (e : Regular A U E) (hx : ∀ i, (i,x i) ∉ U)
    (ha : ∀ i, (i,a i) ∉ U) (different : ∀ i, x i ≠ a i) (D : Finset ι) :
    Chain μ (E x) (Patch.all E x a D) := by
  induction D using Finset.induction_on with
  | empty =>
    rw [Patch.empty]
    exact ⟨0,fun _ => E x,rfl,rfl,fun j h => (Nat.not_lt_zero j h).elim⟩
  | @insert i D hi ih => exact append μ ih (twice e hi (hx _) (ha _) (different _))

theorem copies {W : Family ι Ω} (e : Regular A U E) (w : Regular A ∅ W)
    (hx : ∀ i, (i,x i) ∉ U) (ha : ∀ i, (i,a i) ∉ U)
    (different : ∀ i, x i ≠ a i) (D : Finset ι)
    (L : Finset (Finset ι)) (sub : ∀ H ∈ L, H ⊆ D) :
    Recurrence.box μ (E x \ W x) (test E x a L \ W x) := by
  obtain ⟨d,T,start,last,h⟩ := full (failure e (larger w (Finset.empty_subset _)))
    hx ha different D
  refine ⟨d,T,start,h,?_⟩
  rw [last]
  filter_upwards with z hz
  exact ⟨fun H hH => (hz H (Finset.mem_powerset.mpr (sub H hH))).1,
    (Patch.actual _ _ _ _ hz).2⟩

end MRChecks.Duplicate
#print axioms MRChecks.Duplicate.copies
