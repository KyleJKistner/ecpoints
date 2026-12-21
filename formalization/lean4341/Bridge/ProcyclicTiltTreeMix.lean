import Bridge.PowerExposure

/-!
# Finite assembly of a prefix exposure without conditioning on survival
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree
open Filter Finset
open scoped Topology Classical


open ECPoints.Drift
variable {Ω : Type} {r : Ω → ℕ} {good : Ω → Prop}
    {t : List ℚ} {h : ℕ}

theorem join (b : Ω → Finset Ω)
    (hb : ∀ x, x ∈ b x) (same : ∀ x y, y ∈ b x → b y = b x)
    (s : Finset Ω) (stable : ∀ x ∈ s, b x ⊆ s)
    (branch : ∀ x ∈ s, Exposure r good t h (b x)) : Exposure r good t h s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|⟨x,hx⟩
    · subst s
      exact .drop (by simp)
    have split : s \ b x ⊂ s :=
      ⟨sdiff_subset,fun he => (mem_sdiff.mp (he hx)).2 (hb x)⟩
    have rest : ∀ y ∈ s \ b x, b y ⊆ s \ b x := by
      intro y hy z hz
      obtain ⟨hy,ny⟩ := mem_sdiff.mp hy
      refine mem_sdiff.mpr ⟨stable y hy hz,fun hxz => ny ?_⟩
      rw [← same x z hxz,same y z hz]
      exact hb _
    have a := ih _ split rest (fun y hy => branch y (mem_sdiff.mp hy).1)
    have m := Exposure.mix disjoint_sdiff_self_left a (branch x hx)
    rwa [Finset.disjUnion_eq_union,sdiff_union_of_subset (stable x hx)] at m

theorem split (s : Finset Ω) (P : Ω → Prop) :
    Disjoint (s.filter P) (s.filter fun x => ¬P x) := by
  exact disjoint_left.mpr fun _ hp hn => (mem_filter.mp hn).2 (mem_filter.mp hp).2

theorem glue (s : Finset Ω) (P : Ω → Prop) :
    (s.filter P).disjUnion (s.filter fun x => ¬P x) (split s P) = s := by
  rw [disjUnion_eq_union,filter_union_filter_not_eq]

theorem final_step (s : Finset Ω) (same : ∀ x ∈ s, r x = h) :
    Exposure r good [] h s := by
  have u : Exposure r good [] h (s.filter good) :=
    .finish (fun x hx => ⟨(mem_filter.mp hx).2,same x (mem_filter.mp hx).1⟩)
  have d : Exposure r good [] h (s.filter fun x => ¬good x) :=
    .drop (fun x hx => (mem_filter.mp hx).2)
  simpa only [glue] using Exposure.mix (split s good) u d

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.join
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.glue
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Tree.final_step
