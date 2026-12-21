import Bridge.Support

/-!
# Descent of scalar reciprocity

Under change of support only old sites can contribute on inflated classes.
The added local restrictions factor through the degree quotient.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace ECPoints.Global.Support
open Selmer Primitive Boundary ScalarRealization Procyclic ECPoints.Local.Unramified
open scoped Topology

variable {Γ Ω S T : Type} [Group Γ] [TopologicalSpace Γ] [Group Ω] [TopologicalSpace Ω]
  {A : Sites Γ T} {π : Γ →* Ω} (R : Support A π S) [Fintype S] [Fintype T]

theorem sum_old {Z : Type} [AddCommMonoid Z] (f : T → Z)
    (hf : ∀ v ∉ Set.range R.old, f v = 0) : ∑ s, f (R.old s) = ∑ v, f v := by
  classical
  rw [← Finset.sum_map]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  exact hf v (fun ⟨s,e⟩ => hv (Finset.mem_map.mpr ⟨s,Finset.mem_univ _,e⟩))

variable [∀ v, TopologicalSpace (A.D v)] [∀ v, IsTopologicalGroup (A.D v)]
  [∀ v, CompactSpace (A.D v)] [∀ v, TotallyDisconnectedSpace (A.D v)]
  {k : Type} [Field k] [Finite k] {χ : Ω →* k}

theorem reciprocity (deg : ∀ v ∉ Set.range R.old, Degree (A.inertia v) (A.fr v))
    (H : Conditions (χ.comp π) (𝓝)) (L : Conditions χ (𝓝))
    (K : ∀ v, Conditions ((χ.comp π).comp (A.loc v)) (𝓝))
    (I : ∀ v, (K v).H2 →ₗ[k] k)
    (j : ∀ v g, Filter.Tendsto (A.loc v) (𝓝 g) (𝓝 (A.loc v g)))
    (l : ∀ s g, Filter.Tendsto (R.sites.loc s) (𝓝 g) (𝓝 (R.sites.loc s g)))
    (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (j v) a) = 0)
    (a : L.H2) :
    ∑ s, I (R.old s) (ScalarRealization.res (R.sites.loc s) L (K (R.old s)) (l s) a) = 0 := by
  let p : ∀ g, Filter.Tendsto π (𝓝 g) (𝓝 (π g)) := fun _ => R.quotient.continuous.continuousAt
  let f (v : T) := I v (ScalarRealization.res (A.loc v) H (K v) (j v)
    (ScalarRealization.res π L H p a))
  have he (v : T) : f v = I v (ScalarRealization.res (π.comp (A.loc v)) L (K v)
      (fun g => (p _).comp (j v g)) a) := by
    obtain ⟨z,rfl⟩ := L.cls_surjective a
    rfl
  refine Eq.trans (b := ∑ s, f (R.old s)) (Finset.sum_congr rfl (fun s _ => (he _).symm))
    ((R.sum_old f ?_).trans (recip _))
  intro v hv
  rw [he, scalar_res_zero (deg v hv) (π.comp (A.loc v))
    (R.quotient.continuous.comp (continuous_iff_continuousAt.mpr (j v))) (R.kill v hv) L (K v)]
  simp only [LinearMap.zero_apply,map_zero]

end ECPoints.Global.Support

#print axioms ECPoints.Global.Support.reciprocity
