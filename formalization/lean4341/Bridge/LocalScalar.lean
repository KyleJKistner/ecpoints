import Bridge.LocalCup

/-!
# Comparison of the continuous scalar second cohomology groups

The comparison fixes every inhomogeneous two-cocycle. Composing it with
an arbitrary basis of the OAI Tate line supplies a local coordinate.
Global reciprocity requires a further choice of normalization.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ECPoints.LocalCup
open Function OAI.NumberTheory.Transcendence Arith Arith.LocalCoh Modularity.Def.LocalEP
open Selmer Primitive Boundary ScalarRealization
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime]
  (b : Base p G) {χ : G →* ZMod p} (C : Conditions χ (𝓝))
  (agree : ∀ g, χ g = (b.w g).val)
local notation "k" => ZMod p

omit [Group G] [Fact (Nat.Prime p)] in
theorem lc_iff (a : G → G → k) :
    LC₂ (𝓝) a ↔ IsLocallyConstant (uncurry a) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  constructor
  · rintro h ⟨g,l⟩
    obtain ⟨U,hU,V,hV,e⟩ := h g l
    exact mem_nhds_prod_iff.mpr ⟨U,hU,V,hV,fun ⟨x,y⟩ h => e x h.1 y h.2⟩
  · intro h g l
    obtain ⟨U,hU,V,hV,e⟩ := mem_nhds_prod_iff.mp (h (g,l))
    exact ⟨U,hU,V,hV,fun x hx y hy => @e (x,y) ⟨hx,hy⟩⟩

include agree in
theorem cycles₂_eq : cycles χ (𝓝) = Z2 b.T := by
  ext a
  rw [mem_cycles,lc_iff]
  refine and_congr_right fun _ => ?_
  change d₂ χ a = 0 ↔ ∀ g h i,
    (b.w g).val * a h i + a g (h*i) = a (g*h) i + a g h
  simp only [funext_iff,d₂,Pi.zero_apply,agree,sub_add_eq_add_sub,sub_sub,sub_eq_zero]

def cycles₂ := LinearEquiv.ofEq _ _ (cycles₂_eq b agree)

theorem kills (z : cycles χ (𝓝)) :
    C.cls z = 0 ↔ cls b.T (cycles₂ b agree z) = 0 := by
  rw [C.cls_zero,cls_eq_zero]
  refine exists_congr fun a => and_congr (IsLocallyConstant.iff_eventually_eq _).symm ?_
  change d₁ χ a = z.val ↔ d b.T a = z.val
  have h : d₁ χ a = d b.T a := by
    funext g l
    rw [d₁,agree]
    rfl
  rw [h]

def compare : C.H2 →ₗ[k] H b.T :=
  (LinearMap.range C.cob).liftQ ((cls b.T).comp (cycles₂ b agree).toLinearMap) (by
    intro z hz
    exact (kills b C agree z).mp ((Submodule.Quotient.mk_eq_zero _).mpr hz))

theorem compare_apply (z : cycles χ (𝓝)) :
    compare b C agree (C.cls z) = cls b.T (cycles₂ b agree z) := rfl

def comparison : C.H2 ≃ₗ[k] H b.T :=
  LinearEquiv.ofBijective (compare b C agree) (by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      obtain ⟨z,rfl⟩ := (LinearMap.range C.cob).mkQ_surjective x
      exact (kills b C agree z).mpr hx
    · intro y
      obtain ⟨u,rfl⟩ := cls_surjective y
      obtain ⟨z,rfl⟩ := (cycles₂ b agree).surjective u
      exact ⟨C.cls z,rfl⟩)

variable [IsTopologicalGroup G]

def coordinate : C.H2 ≃ₗ[k] k :=
  (comparison b C agree).trans (H_line b).some.symm

end ECPoints.LocalCup
#print axioms ECPoints.LocalCup.comparison
#print axioms ECPoints.LocalCup.coordinate
