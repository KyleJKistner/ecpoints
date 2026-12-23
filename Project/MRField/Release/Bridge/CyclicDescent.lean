import MRField.Release.Bridge.CyclicHyperplane

/-!
# Descent of a scalar cocycle to a quotient

A cocycle vanishing whenever one argument lies in the kernel descends
as a continuous cocycle. We work on cochains and use the quotient
topology on the product.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Function Filter Topology

section Algebra
variable {G H k : Type} [Group G] [Group H] [Field k]
  (r : G →* H) {χ : H →* k} {z : G → G → k}

def Vanishes (z : G → G → k) : Prop :=
  ∀ i, r i = 1 → ∀ g, z i g = 0 ∧ z g i = 0

theorem factors (hd : s2 (χ.comp r) z = 0) (h : Vanishes r z) : Factors₂ r z := by
  have eq (g a b : G) :
      χ (r g) * z a b - z (g*a) b + z g (a*b) - z g a = 0 :=
    congrFun (congrFun (congrFun hd g) a) b
  intro g g' a a' eg ea
  have hi : r (g'*g⁻¹) = 1 := by rw [map_mul,map_inv,eg,mul_inv_cancel]
  have hj : r (a⁻¹*a') = 1 := by rw [map_mul,map_inv,ea,inv_mul_cancel]
  have l := eq (g'*g⁻¹) g a
  rw [hi,map_one,one_mul,inv_mul_cancel_right,(h _ hi _).1,(h _ hi _).1,add_zero,
    sub_zero,sub_eq_zero] at l
  have e := eq g' a (a⁻¹*a')
  rw [(h _ hj _).2,(h _ hj _).2,mul_inv_cancel_left,mul_zero,sub_zero,zero_add,
    sub_eq_zero] at e
  exact l.trans e.symm

end Algebra

section Descent
variable {G H k : Type} [Group G] [Group H] [Field k]
  [TopologicalSpace G] [TopologicalSpace H]
  (r : G →* H) (χ : H →* k)

theorem descend_cycle (sur : Surjective r) (op : IsOpenMap r)
    {z : G → G → k} (hz : LC₂ (𝓝) z) (hd : s2 (χ.comp r) z = 0) (h : Vanishes r z) :
    ∃ w : cycles χ (𝓝), ∀ g a, w.val (r g) (r a) = z g a := by
  obtain ⟨w,hw⟩ := descent_two sur (factors r hd h)
  refine ⟨⟨w,mem_cycles.mpr ⟨?_,?_⟩⟩,hw⟩
  · intro x y
    obtain ⟨g,rfl⟩ := sur x
    obtain ⟨a,rfl⟩ := sur y
    obtain ⟨U,hU,V,hV,hUV⟩ := hz g a
    refine ⟨_,op.image_mem_nhds hU,_,op.image_mem_nhds hV,?_⟩
    rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    rw [hw,hw,hUV i hi j hj]
  · funext x y t
    obtain ⟨g,rfl⟩ := sur x
    obtain ⟨a,rfl⟩ := sur y
    obtain ⟨b,rfl⟩ := sur t
    rw [Boundary.d₂,← map_mul,← map_mul,hw,hw,hw,hw]
    exact congrFun (congrFun (congrFun hd g) a) b

end Descent

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
local notation "π" => QuotientGroup.mk' (ramKernel S)

theorem descend_gks {z : GK K → GK K → ZMod p} (hz : LC₂ (𝓝) z)
    (hd : s2 (tateLine K p) z = 0)
    (h : ∀ i ∈ ramKernel S, ∀ g, z i g = 0 ∧ z g i = 0) :
    ∃ w : cycles (quotientTate S p away) (𝓝), ∀ g a, w.val (π g) (π a) = z g a :=
  descend_cycle π (quotientTate S p away) (QuotientGroup.mk'_surjective _)
    (QuotientGroup.isOpenMap_coe) hz hd
    (fun i hi => h i (QuotientGroup.eq_one_iff _ |>.mp hi))

theorem exists_inflation (z : cycles (tateLine K p) (𝓝)) {b : GK K → ZMod p}
    (hb : LC₁ (𝓝) b) (h : ∀ i ∈ ramKernel S, ∀ g,
      s1 (tateLine K p) b i g = z.val i g ∧ s1 (tateLine K p) b g i = z.val g i) :
    ∃ w, inflate S away w = (absoluteConditions K p).cls z := by
  let d : cycles (tateLine K p) (𝓝) := ⟨_,(absoluteConditions K p).cob_mem b hb⟩
  obtain ⟨hz,hd⟩ := mem_cycles.mp (z-d).property
  obtain ⟨w,hw⟩ := descend_gks S away hz hd (fun i hi g =>
    ⟨sub_eq_zero.mpr (h i hi g).1.symm, sub_eq_zero.mpr (h i hi g).2.symm⟩)
  have hzero : (absoluteConditions K p).cls d = 0 :=
    ((absoluteConditions K p).cls_zero d).mpr ⟨b,hb,rfl⟩
  have he : pull π (fun _ => QuotientGroup.continuous_mk.continuousAt)
      (quotientTate S p away) w = z-d := Subtype.ext (funext₂ hw)
  refine ⟨(quotientConditions S away).cls w,?_⟩
  exact (congrArg (absoluteConditions K p).cls he).trans (by rw [map_sub,hzero,sub_zero])

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.descend_gks
#print axioms ECPoints.Global.Cyclic.exists_inflation
