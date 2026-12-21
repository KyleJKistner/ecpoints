import Bridge.CyclicDescent

/-!
# Normality of the right kernel

Once the left kernel contains N, testing the right kernel on just
one inertia group at each outside place suffices.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Function Filter Topology

section Kernel

variable {G k : Type} [Group G] [Field k] {χ : G →* k} {z : G → G → k}
  {N : Subgroup G}

structure LeftZero (N : Subgroup G) (χ : G →* k) (z : G → G → k) : Prop where
  closed : s2 χ z = 0
  trivial : N ≤ χ.ker
  left : ∀ i ∈ N, ∀ g, z i g = 0

namespace LeftZero

variable (L : LeftZero N χ z)
include L

theorem cycle (g a b : G) :
    χ g * z a b - z (g*a) b + z g (a*b) - z g a = 0 :=
  congrFun (congrFun (congrFun L.closed g) a) b

theorem at_one (g : G) : z g 1 = 0 := by
  have e := L.cycle g 1 1
  rw [L.left _ (one_mem _) _,mul_zero,mul_one,mul_one,zero_sub,neg_add_cancel,zero_sub,
    neg_eq_zero] at e
  exact e

theorem left_mul {i : G} (hi : i ∈ N) (g t : G) : z (i*g) t = z g t := by
  have e := L.cycle i g t
  rw [show χ i = 1 from L.trivial hi,one_mul,L.left _ hi,L.left _ hi,
    add_zero,sub_zero,sub_eq_zero] at e
  exact e.symm

variable [N.Normal]

theorem right_mul {i : G} (hi : i ∈ N) (g t : G) : z (g*i) t = z g t := by
  have e := L.left_mul (Subgroup.Normal.conj_mem (inferInstance : N.Normal) i hi g) g t
  rw [inv_mul_cancel_right] at e
  exact e

theorem insert {i : G} (hi : i ∈ N) (g t : G) : z g (i*t) = z g t + z g i := by
  have e := L.cycle g i t
  rw [L.left _ hi,mul_zero,L.right_mul hi] at e
  linear_combination e

def kernel : Subgroup G where
  carrier := {i | i ∈ N ∧ ∀ g, z g i = 0}
  one_mem' := ⟨one_mem _,L.at_one⟩
  mul_mem' := by
    rintro i j ⟨hi,e⟩ ⟨hj,f⟩
    exact ⟨mul_mem hi hj,fun g => by rw [L.insert hi,e,f,zero_add]⟩
  inv_mem' := by
    rintro i ⟨hi,e⟩
    refine ⟨inv_mem hi,fun g => ?_⟩
    have r := L.insert hi g i⁻¹
    rw [mul_inv_cancel,L.at_one,e,add_zero] at r
    exact r.symm

instance : L.kernel.Normal where
  conj_mem := by
    rintro i ⟨hi,e⟩ h
    have hc := Subgroup.Normal.conj_mem (inferInstance : N.Normal) i hi h
    refine ⟨hc,fun g => ?_⟩
    have a := L.cycle g h i
    rw [e h,e (g*h),mul_zero,sub_zero,zero_add,sub_eq_zero] at a
    have b := L.insert hc g h
    rw [inv_mul_cancel_right,a] at b
    exact (add_left_cancel (show z g h + z g (h*i*h⁻¹) = z g h + 0 by
      rw [add_zero,← b]))

theorem closed_kernel [TopologicalSpace G] (hN : IsClosed (N : Set G)) (hz : LC₂ (𝓝) z) :
    IsClosed (L.kernel : Set G) := by
  have lc (g : G) : IsLocallyConstant (z g) :=
    ((ECPoints.LocalCup.lc_iff z).mp hz).comp_continuous
      (continuous_const.prodMk continuous_id)
  change IsClosed ((N : Set G) ∩ {i | ∀ g, z g i = 0})
  rw [Set.ofPred_forall]
  exact hN.inter (isClosed_iInter fun g => (lc g).isClosed_fiber 0)

end LeftZero
end Kernel

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)

theorem descend_on_inertia (z : cycles (tateLine K p) (𝓝)) {b : GK K → ZMod p}
    (hb : LC₁ (𝓝) b)
    (hl : ∀ i ∈ ramKernel S, ∀ g, s1 (tateLine K p) b i g = z.val i g)
    (hr : ∀ v ∉ S, ∀ i ∈ inertiaGroup v, ∀ g, s1 (tateLine K p) b g i = z.val g i) :
    ∃ w, inflate S away w = (absoluteConditions K p).cls z := by
  let d : cycles (tateLine K p) (𝓝) := ⟨_,(absoluteConditions K p).cob_mem b hb⟩
  obtain ⟨hz,hd⟩ := mem_cycles.mp (z-d).property
  have L : LeftZero (ramKernel S) (tateLine K p) (z-d).val :=
    ⟨hd,ramKernel_tate S p away,fun i hi g => sub_eq_zero.mpr (hl i hi g).symm⟩
  have h : ramKernel S ≤ L.kernel :=
    ramKernel_le_normal S (L.closed_kernel inferInstance hz) (fun v hv i hi =>
      ⟨inertiaGroup_le_ramKernel S hv hi,fun g => sub_eq_zero.mpr (hr v hv i hi g).symm⟩)
  refine exists_inflation S away z hb (fun i hi g => ⟨hl i hi g,?_⟩)
  exact (sub_eq_zero.mp ((h hi).2 g)).symm

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.descend_on_inertia
