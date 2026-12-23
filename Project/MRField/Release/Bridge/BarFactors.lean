import MRField.Release.Selmer.ContinuousTailBar
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Uniform finite quotients for the archive's continuous bar cochains

A uniform open normal subgroup can be chosen in every argument, without
finiteness assumptions on the target. We only need compactness and the
topological group axioms. A finite quotient in the first argument suffices
for the dimension shift.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Global

open Filter Function Selmer Selmer.ContinuousTail Primitive
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G]
variable {T X Y : Type}

/-- Local constancy of a family as a function of its first argument,
with the second argument varying over a compact space. -/
theorem lc_family [TopologicalSpace T] [TopologicalSpace X] [CompactSpace X]
    {f : T × X → Y} (h : IsLocallyConstant f) :
    IsLocallyConstant (fun t x => f (t,x)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  let U : Set (T × X) := {z | f z = f (t,z.2)}
  have hu : IsOpen U :=
    (h.prodMk (h.comp_continuous (continuous_const.prodMk continuous_snd)))
      {p | p.1 = p.2}
  have e : ({t} : Set T) ×ˢ (Set.univ : Set X) ⊆ U := by
    rintro ⟨a,x⟩ ⟨ha,_⟩
    change a = t at ha
    subst a
    rfl
  obtain ⟨u,v,ho,_,hs,hv,sub⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hu e
  filter_upwards [ho.mem_nhds (hs rfl)] with a ha
  exact funext fun x => sub (show (a,x) ∈ u ×ˢ v from ⟨ha,hv (Set.mem_univ _)⟩)

section Group

variable [IsTopologicalGroup G] [CompactSpace G]

theorem lc_quotient {f : G → Y} (h : IsLocallyConstant f) :
    ∃ U : OpenNormalSubgroup G, ∀ x y : G,
      (x : G ⧸ U.toSubgroup) = y → f x = f y := by
  have h' : IsLocallyConstant (fun u x : G => f (x*u)) :=
    lc_family (f := fun z : G × G => f (z.2*z.1))
      (h.comp_continuous (continuous_snd.mul continuous_fst))
  obtain ⟨U,hu⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (h'.isClopen_fiber f) (show (fun x : G => f (x*1)) = f from funext fun x =>
      congrArg f (mul_one x))
  refine ⟨U,fun x y he => ?_⟩
  have eq : f (x*(x⁻¹*y)) = f x := congrFun (hu (QuotientGroup.eq.mp he)) x
  rw [mul_inv_cancel_left] at eq
  exact eq.symm

/-- Uniform finite factorization of the leading argument. -/
theorem lc_quotient_first [TopologicalSpace T] [CompactSpace T]
    {f : G × T → Y} (h : IsLocallyConstant f) :
    ∃ U : OpenNormalSubgroup G, ∀ x y : G,
      (x : G ⧸ U.toSubgroup) = y → ∀ t, f (x,t) = f (y,t) := by
  obtain ⟨U,hu⟩ := lc_quotient (lc_family h)
  exact ⟨U,fun x y e t => congrFun (hu x y e) t⟩

end Group

namespace Tables

@[instance_reducible] def topology (G : Type) [TopologicalSpace G] : ∀ n, TopologicalSpace (Args G n)
  := Nat.rec (motive := fun n => TopologicalSpace (Args G n))
    (inferInstanceAs (TopologicalSpace PUnit)) fun n t =>
      letI := t
      inferInstanceAs (TopologicalSpace (G × Args G n))

attribute [local instance] topology

omit [Group G] in
theorem filters (n : ℕ) : argFilter (𝓝 : G → Filter G) n = 𝓝 := by
  induction n with
  | zero =>
    change (pure : PUnit → Filter PUnit) = 𝓝
    exact (nhds_discrete _).symm
  | succ n ih =>
    funext ⟨g,t⟩
    change (𝓝 g ×ˢ argFilter (𝓝) n t) = 𝓝 (g,t)
    rw [ih,nhds_prod_eq]

omit [Group G] in
theorem compact [CompactSpace G] (n : ℕ) : CompactSpace (Args G n) := by
  induction n with
  | zero => exact inferInstanceAs (CompactSpace PUnit)
  | succ n ih =>
    have := ih
    exact inferInstanceAs (CompactSpace (G × Args G n))

attribute [local instance] compact

variable [CompactSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] in
/-- Two tuples in the same pair of fibres modulo a smaller normal subgroup
also match modulo a larger one. -/
theorem coarsen {U V : Subgroup G} [U.Normal] [V.Normal] (le : U ≤ V)
    (n : ℕ) {s t : Args G n}
    (eq : reindex (QuotientGroup.mk' U) n s = reindex (QuotientGroup.mk' U) n t) :
    reindex (QuotientGroup.mk' V) n s = reindex (QuotientGroup.mk' V) n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (s.1 : G ⧸ U) = t.1 := congrArg Prod.fst eq
    exact Prod.ext (QuotientGroup.eq.mpr (le (QuotientGroup.eq.mp h))) (ih (congrArg Prod.snd eq))

/-- The entire continuous table factors through one finite group quotient. -/
theorem finite_factor (n : ℕ) {f : Args G n → Y}
    (h : LC₁ (argFilter (𝓝) n) f) :
    ∃ U : OpenNormalSubgroup G, ∀ s t : Args G n,
      reindex (QuotientGroup.mk' U.toSubgroup) n s =
        reindex (QuotientGroup.mk' U.toSubgroup) n t → f s = f t := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨U,_⟩ := lc_quotient (G := G) (IsLocallyConstant.const ())
    exact ⟨U,by rintro ⟨⟩ ⟨⟩ _; rfl⟩
  | succ n ih =>
    rw [filters] at h
    have hf : IsLocallyConstant (f : G × Args G n → Y) :=
      (IsLocallyConstant.iff_eventually_eq f).mpr h
    have h' : LC₁ (argFilter (𝓝) n) (fun t g => f (g,t)) := by
      rw [filters]
      exact (IsLocallyConstant.iff_eventually_eq _).mp
        (lc_family (f := fun y : Args G n × G => f y.swap) (hf.comp_continuous continuous_swap))
    obtain ⟨U,hu⟩ := lc_quotient_first hf
    obtain ⟨V,hv⟩ := ih h'
    let W := U ⊓ V
    have l : W.toSubgroup ≤ U.toSubgroup := fun _ h => h.1
    have r : W.toSubgroup ≤ V.toSubgroup := fun _ h => h.2
    refine ⟨W,fun s t e => ?_⟩
    have he : (s.1 : G ⧸ W.toSubgroup) = t.1 := congrArg Prod.fst e
    exact (hu _ _ (QuotientGroup.eq.mpr (l (QuotientGroup.eq.mp he))) s.2).trans
      (congrFun (hv _ _ (coarsen r n (congrArg Prod.snd e))) t.1)

end Tables
end ECPoints.Global

#print axioms ECPoints.Global.Tables.finite_factor
