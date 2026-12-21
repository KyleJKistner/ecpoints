import Bridge.SylowOrdinary
import Bridge.ProcyclicEmbeddings

/-!
# Comparing scalar tests with a different presentation of the subgroup

A point over each place of the auxiliary field suffices. Its
embedding is allowed to differ from the orbit representative by
an arbitrary element of the global group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7800

namespace ECPoints.Global.PermutationTest
open OAI.NumberTheory.Transcendence Arith Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary Bar
open Function Module Representation
open scoped Topology
attribute [local instance] factInterp

variable {Γ X S : Type} [Group Γ] [TopologicalSpace Γ] [MulAction Γ X]
  {U : Subgroup Γ} (A : Sites Γ S) [∀ v, TopologicalSpace (A.D v)]
  (o : Orbit U X) {D : Type} [Group D] [TopologicalSpace D]

theorem adjust (r : D →* U) (v : S) (σ : Γ)
    (l : D →* A.D v) (hl : Continuous l)
    (e : ∀ g, (r g).val = σ⁻¹ * A.loc v (l g) * σ) :
    ∃ (x : X) (c : U) (u : D →* stab A v x), Continuous u ∧
      ∀ g, theta A o v x (u g) = MulAut.conj c (r g) := by
  let x := σ • o.pt
  let c : U := ⟨(o.t x)⁻¹ * σ,by rw [o.mem,mul_smul]; exact o.inv_t x⟩
  have fix (g : D) : l g ∈ stab A v x := by
    change A.loc v (l g) • (σ • o.pt) = σ • o.pt
    have eq : A.loc v (l g) * σ = σ * (r g).val := by
      rw [e,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
    rw [← mul_smul,eq,mul_smul,(o.mem _).mp (r g).property]
  let u := l.codRestrict (stab A v x) fix
  refine ⟨x,c,u,hl.subtype_mk _,fun g => Subtype.ext ?_⟩
  rw [theta_val,MulAut.conj_apply,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,e]
  change (o.t x)⁻¹ * A.loc v (l g) * o.t x =
    (o.t x)⁻¹ * σ * (σ⁻¹ * A.loc v (l g) * σ) * ((o.t x)⁻¹ * σ)⁻¹
  simp only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

variable {p : Nat.Primes}
local notation "k" => ZMod p

theorem exact_iff (z : LocalCoh.Z2 (scalar p U)) (r : D →* U) :
    ExactAt r z ↔ Procyclic.SplitAt (scalar p U) z.val r := by
  simp only [ExactAt,Procyclic.SplitAt,IsLocallyConstant.iff_eventually_eq,funext_iff]
  rfl

theorem cycle (z : LocalCoh.Z2 (scalar p U)) : Procyclic.Cycle (scalar p U) z.val := by
  refine ⟨fun _ => Filter.Eventually.of_forall fun _ => rfl,
    (LocalCup.lc_iff _).mpr z.property.1,?_⟩
  funext g h i
  simp only [d2,Pi.zero_apply,sub_add_eq_add_sub,sub_sub,sub_eq_zero]
  exact z.property.2 g h i

variable [IsTopologicalGroup Γ]

theorem exact_of_induced (hloc : ∀ v, Continuous (A.loc v))
    (z : LocalCoh.Z2 (scalar p U)) (ht : ∀ v x, ExactAt (theta A o v x) z)
    (r : D →* U) (hr : Continuous r)
    (h : ∃ (v : S) (σ : Γ) (l : D →* A.D v), Continuous l ∧
      ∀ g, (r g).val = σ⁻¹ * A.loc v (l g) * σ) : ExactAt r z := by
  obtain ⟨v,σ,l,hl,e⟩ := h
  obtain ⟨x,c,u,hu,he⟩ := adjust A o r v σ l hl e
  exact (exact_iff z r).mpr ((cycle z).conjugate_split
    (continuous_theta A o v x (hloc v)) hr u hu c he ((exact_iff z _).mp (ht v x)))

omit [IsTopologicalGroup Γ] in
theorem eval_of_induced (z : LocalCoh.Z (scalar p U))
    (ht : ∀ v x g, z.val (theta A o v x g) = 0)
    (r : D →* U) (h : ∃ (v : S) (σ : Γ) (l : D →* A.D v), Continuous l ∧
      ∀ g, (r g).val = σ⁻¹ * A.loc v (l g) * σ) (g : D) : z.val (r g) = 0 := by
  obtain ⟨v,σ,l,hl,e⟩ := h
  obtain ⟨x,c,u,_,he⟩ := adjust A o r v σ l hl e
  have h₀ : z.val 1 = 0 := by simpa using z.property.2 1 1
  have h₁ := z.property.2 c c⁻¹
  have h₂ := ht v x (u g)
  rw [he,MulAut.conj_apply,z.property.2,z.property.2] at h₂
  rw [mul_inv_cancel,h₀] at h₁
  simp only [scalar,trivial_apply] at h₁ h₂
  rw [add_left_comm,← h₁,add_zero] at h₂
  exact h₂

variable {F : Type} [Group F] [TopologicalSpace F] (j : F ≃ₜ* U)

def pull_two (z : LocalCoh.Z2 (scalar p U)) : LocalCoh.Z2 (scalar p F) :=
  ⟨fun g h => z.val (j g) (j h),z.property.1.comp_continuous
    ((j.continuous.comp continuous_fst).prodMk (j.continuous.comp continuous_snd)),fun g h i => by
      simp only [map_mul]
      exact z.property.2 _ _ _⟩

def push_one : LocalCoh.Z (scalar p F) →ₗ[k] LocalCoh.Z (scalar p U) where
  toFun z := ⟨z.val ∘ j.symm,z.property.1.comp_continuous j.symm.continuous,fun g h => by
    simp only [comp_apply,map_mul]
    exact z.property.2 _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {Y : Type} {N : Y → Type} [∀ v, Group (N v)] [∀ v, TopologicalSpace (N v)]
  (r : ∀ v, N v →* F)
  (covered : ∀ v, ∃ (w : S) (σ : Γ) (l : N v →* A.D w), Continuous l ∧
    ∀ g, (j (r v g)).val = σ⁻¹ * A.loc w (l g) * σ)
  [Fintype S]

include covered in
theorem tests (hloc : ∀ v, Continuous (A.loc v)) (hr : ∀ v, Continuous (r v))
    (exactness : ∀ z : LocalCoh.Z2 (scalar p F),
      (∀ v, ∃ b : N v → k, IsLocallyConstant b ∧
        ∀ g h, b h - b (g*h) + b g = z.val (r v g) (r v h)) →
      ∃ b : F → k, IsLocallyConstant b ∧ ∀ g h, b h - b (g*h) + b g = z.val g h)
    {W : Type} [AddCommGroup W] [Module k W] (f : W →ₗ[k] LocalCoh.Z (scalar p F))
    (lower : 2 * count A X + Nat.card X ≤ 2 * finrank k W)
    (detect : ∀ a, (∀ v g, (f a).val (r v g) = 0) → a = 0) :
    Tests A o p := by
  let q := fun v => j.toMulEquiv.toMonoidHom.comp (r v)
  constructor
  · intro z hz
    have h (v : Y) := exact_of_induced A o hloc z hz (q v)
      (j.continuous.comp (hr v)) (covered v)
    obtain ⟨b,hb,db⟩ := exactness (pull_two j z) h
    rw [LocalCoh.cls_eq_zero]
    refine ⟨b ∘ j.symm,hb.comp_continuous j.symm.continuous,?_⟩
    funext g i
    change b (j.symm i) - b (j.symm (g*i)) + b (j.symm g) = z.val g i
    rw [map_mul,db]
    change z.val (j (j.symm g)) (j (j.symm i)) = _
    rw [j.apply_symm_apply,j.apply_symm_apply]
  · refine ⟨W,inferInstance,inferInstance,(push_one j).comp f,lower,fun a ha => detect a ?_⟩
    intro v g
    have e := eval_of_induced A o _ ha (q v) (covered v) g
    change (f a).val (j.symm (j (r v g))) = 0 at e
    rwa [j.symm_apply_apply] at e

end ECPoints.Global.PermutationTest

#print axioms ECPoints.Global.PermutationTest.tests
