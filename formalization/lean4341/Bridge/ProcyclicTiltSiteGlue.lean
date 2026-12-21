import Bridge.PowerLocalConditioning

/-!
# Local bounds on possibly repeated disjoint rows

One representative is enough. A row containing further exceptional
records can charge each of them its original weight.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site
open Filter Finset
open scoped Topology Classical


variable {B D : Type} [Fintype B] (f : B → ℝ)

omit [Fintype B] in
private theorem patch_aux (F : D → Finset B)
    (eq : ∀ i j, (F i ∩ F j).Nonempty → F i = F j)
    (le : ∀ i, ∑ y ∈ F i, f y ≤ 0) (s : Finset B)
    (cover : ∀ x ∈ s, 0 < f x → ∃ i, x ∈ F i ∧ F i ⊆ s) :
    ∑ y ∈ s, f y ≤ 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ x ∈ s, 0 < f x
    · obtain ⟨x,hx,pos⟩ := h
      obtain ⟨i,mem,sub⟩ := cover x hx pos
      have hle : ∑ y ∈ s \ F i, f y ≤ 0 := by
        apply ih _ (sdiff_ssubset sub ⟨x,mem⟩)
        intro y hy py
        obtain ⟨hys,hout⟩ := mem_sdiff.mp hy
        obtain ⟨j,mj,sj⟩ := cover y hys py
        refine ⟨j,mj,fun z hz => mem_sdiff.mpr ⟨sj hz,fun hz' => ?_⟩⟩
        exact hout ((eq j i ⟨z,mem_inter.mpr ⟨hz,hz'⟩⟩) ▸ mj)
      rw [← sum_sdiff sub]
      exact add_nonpos hle (le i)
    exact sum_nonpos fun x hx => le_of_not_gt fun g => h ⟨x,hx,g⟩

theorem patch (F : D → Set B)
    (eq : ∀ i j, (F i ∩ F j).Nonempty → F i = F j)
    (le : ∀ i, ∑ y : ↥(F i), f y.val ≤ 0)
    (cover : ∀ x, 0 < f x → ∃ i, x ∈ F i) :
    ∑ y, f y ≤ 0 := by
  let s := fun i => univ.filter (fun y => y ∈ F i)
  have hs (i) (y) : y ∈ s i ↔ y ∈ F i := by simp [s]
  refine patch_aux f s ?_ ?_ _ ?_
  · rintro i j ⟨z,hz⟩
    obtain ⟨hi,hj⟩ := mem_inter.mp hz
    have he := eq i j ⟨z,(hs i z).mp hi,(hs j z).mp hj⟩
    ext
    rw [hs,hs,he]
  · intro i
    rw [sum_subtype (s i) (hs i) f]
    exact le i
  intro x _ hx
  obtain ⟨i,hi⟩ := cover x hx
  exact ⟨i,(hs i x).mpr hi,subset_univ _⟩


theorem patch_bound (F : D → Set B) (R : B → Prop) (c : ℝ)
    (eq : ∀ i j, (F i ∩ F j).Nonempty → F i = F j)
    (cover : ∀ x, ¬ R x → ∃ i, x ∈ F i)
    (bound : ∀ x, f x ≤ 1) (pos : 0 ≤ c)
    (cap : ∀ i, ∃ K : ↥(F i) → ℝ,
      (∀ y, 0 ≤ K y) ∧ (∀ y, ¬ R y.val → f y.val ≤ K y) ∧
        ∑ y, K y ≤ Fintype.card ↥(F i) * c) :
    ∑ y, f y ≤ (univ.filter R).card + Fintype.card B * c := by
  let u := fun y => f y - (if R y then (1:ℝ) else 0) - c
  have sub (x) (h : R x) : f x - (if R x then (1:ℝ) else 0) ≤ 0 := by
    rw [ite_eq_left h]
    exact sub_nonpos.mpr (bound x)
  have row (i) : ∑ y : ↥(F i), u y.val ≤ 0 := by
    obtain ⟨K,hn,hk,tot⟩ := cap i
    unfold u
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_nonpos]
    refine (sum_le_sum (fun y _ => ?_)).trans tot
    by_cases h : R y.val
    · exact (sub y.val h).trans (hn y)
    rw [ite_eq_right h,sub_zero]
    exact hk y h
  have hit (x) (hx : 0 < u x) := cover x fun h =>
    (sub x h).not_gt (lt_of_le_of_lt pos (sub_pos.mp hx))
  have h := patch u F eq row hit
  unfold u at h
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_boole] at h
  linarith only [h]

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.patch

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Site.patch_bound
