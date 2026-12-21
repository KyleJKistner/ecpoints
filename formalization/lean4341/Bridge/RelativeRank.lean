import Bridge.RelativeTuples

/-!
# A relative rank criterion for finite abelian characters

Only tuples in the image of the scaled projector need geometric divisions.
This avoids taking kernels through an unsaturated rational point map.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200

namespace ECPoints.RelativeTwist
open Function

variable {D : Type} [AddCommGroup D] (B : AddSubgroup D) [Fintype B]

variable {G A : Type} [Group G] [AddCommGroup A]
  (a : G →* AddMonoid.End A) (χ : Additive G →+ D)

theorem conjugates (sur : Surjective χ) (x : A)
    (fixed : ∀ g : G, χ (.ofMul g) = 0 → a g x = x) :
    ∃ u : D → A, u 0 = x ∧ ∀ g : G, ∀ i : D, a g (u i) = u (i+χ (.ofMul g)) := by
  choose σ hσ using (show ∀ i, ∃ g : G, χ (.ofMul g) = i from fun i => by
    obtain ⟨g,h⟩ := sur i
    exact ⟨g.toMul,h⟩)
  refine ⟨fun i => a (σ i) x,fixed _ (hσ 0),fun g i => ?_⟩
  let j := i + χ (.ofMul g)
  have hh : χ (.ofMul ((σ j)⁻¹ * (g * σ i))) = 0 := by
    change χ (-Additive.ofMul (σ j) + (.ofMul g + .ofMul (σ i))) = 0
    rw [map_add,map_add,map_neg,hσ,hσ,add_comm _ i]
    exact neg_add_cancel _
  have he := congrArg (a (σ j)) (fixed _ hh)
  change (a (σ j) * a ((σ j)⁻¹ * (g * σ i))) x = a (σ j) x at he
  rw [← map_mul,mul_inv_cancel_left,map_mul] at he
  exact he

theorem relative_trace (sur : Surjective χ) (x : A)
    (fixed : ∀ g : G, χ (.ofMul g) = 0 → a g x = x) :
    ∃ (u : D → A) (t : A), (∀ g, action B a χ g (project B u) = project B u) ∧
      (∀ g : G, χ (.ofMul g) ∈ B → a g t = t) ∧
      (project B u).val 0 = Fintype.card B • x - t := by
  obtain ⟨u,hu,orb⟩ := conjugates a χ sur x fixed
  have ht (g : G) (i : D) : a g (trace B u i) = trace B u (i + χ (.ofMul g)) := by
    unfold trace
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [orb,add_right_comm]
  refine ⟨u,trace B u 0,fun g => ?_,fun g hg => ?_,?_⟩
  · apply Subtype.ext
    funext i
    rw [action_apply,project_apply,project_apply,map_sub,map_nsmul,orb,ht,sub_add_cancel]
  · exact (ht g 0).trans (trace_add B u 0 ⟨_,hg⟩)
  · rw [project_apply,hu]

theorem rank_of_division {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] (f : M →+ N) (j : N →+ A)
    (hf : Injective f) (hj : Injective j) (sur : Surjective χ)
    (old : ∀ t : A, (∀ g : G, χ (.ofMul g) ∈ B → a g t = t) → t ∈ (j.comp f).range)
    (top : ∀ x : A, x ∈ j.range ↔ ∀ g : G, χ (.ofMul g) = 0 → a g x = x)
    {k n : ℕ} (hk : 0 < k) (hlt : k * Fintype.card B < n)
    (divide : ∀ v : D → A, (∀ g, action B a χ g (project B v) = project B v) →
      ∃ y : Tuples B A, (∀ g, action B a χ g y = y) ∧ IsOfFinAddOrder (k • project B v - n • y)) :
    Module.rank ℤ N = Module.rank ℤ M := by
  apply FG.rank_of_division_torsion f hf (Nat.mul_pos hk (Fintype.card_pos (α := B))) hlt
  intro x
  obtain ⟨z,t,hz,ht,h0⟩ := relative_trace B a χ sur (j x) ((top _).mp ⟨x,rfl⟩)
  obtain ⟨y,hy,hd⟩ := divide z hz
  have hy₀ : y.val 0 ∈ j.range := by
    apply (top _).mpr
    intro g hg
    have h := congrFun (congrArg Subtype.val (hy g)) 0
    rw [action_apply,hg,sub_zero] at h
    exact h
  obtain ⟨w,hw⟩ := hy₀
  obtain ⟨u,hu⟩ := old t ht
  obtain ⟨m,hm,hz'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hd
  refine ⟨w,m,hm,m • k • u,hj ?_⟩
  have he : m • (k • (project B z).val 0 - n • y.val 0) = 0 := congrFun (congrArg Subtype.val hz') 0
  rw [h0,smul_sub k,sub_right_comm,smul_sub,sub_eq_zero] at he
  simp only [map_nsmul,map_sub]
  rw [← AddMonoidHom.comp_apply,hu,hw,mul_smul k (Fintype.card B)]
  exact he.symm

end ECPoints.RelativeTwist

#print axioms ECPoints.RelativeTwist.relative_trace
#print axioms ECPoints.RelativeTwist.rank_of_division
