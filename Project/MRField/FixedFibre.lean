import MRField.TestLaw
import MRField.BalancedFibres

/-! # Uniformity on a subgroup after removing a set of fixed-field values -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace MRField.Sites
open Detection Function
open scoped Classical BigOperators
variable {G Γ D : Type} [Group G] [Group Γ] [Group D] {π : G →* Γ} {f : Γ →* D}
    {X Y Ω : Type} {δ c : ℝ}

namespace Slice
variable (H : Subgroup Γ) (f : Γ →* D) (B : Set D)

def values : Set D := (H.map f : Set D) ∩ B

theorem preimage (hk : f.ker ≤ H) (g : Γ) :
    f g ∈ values H f B ↔ g ∈ H ∧ f g ∈ B := by
  constructor
  · rintro ⟨⟨h,hh,he⟩,hb⟩
    have h₀ : g*h⁻¹ ∈ H := hk (by rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel])
    exact ⟨by simpa only [mul_assoc,inv_mul_cancel,mul_one] using H.mul_mem h₀ hh,hb⟩
  exact fun h => ⟨⟨g,h.1,rfl⟩,h.2⟩

def index (hk : f.ker ≤ H) :
    {x : H // f x.val ∈ B} ≃ {x : Γ // f x ∈ values H f B} where
  toFun z := ⟨z.val.val,(preimage H f B hk _).mpr ⟨z.val.prop,z.prop⟩⟩
  invFun x := ⟨⟨x.val,((preimage H f B hk _).mp x.prop).1⟩,x.prop.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem close_equiv {A T : Type} [Fintype A] [Fintype T] [Fintype Ω]
    {r : Ω → A} (h : Packet.Close r δ) (e : A ≃ T) :
    Packet.Close (e ∘ r) δ := by
  intro u hu
  have he : (𝔼 a, u (e a)) = 𝔼 t, u t :=
    Fintype.expect_equiv e _ _ fun _ => rfl
  simpa only [he,comp_apply] using h (fun a => u (e a)) (fun a => hu _)

end Slice

structure SampleLaw [Fintype X] (π : G →* Γ) (f : Γ →* D)
    (δ : ℝ) (good : X → G → Prop) where
  Ω : Type
  [finite : Fintype Ω]
  [inhabited : Nonempty Ω]
  choice : Ω → X
  element : Ω → G
  represents : ∀ z, good (choice z) (element z)
  U : Set D
  [targets : Fintype {x : Γ // f x ∈ U}]
  record : Ω → {x : Γ // f x ∈ U}
  agrees : ∀ z, (record z).val = π (element z)
  weight : ℝ
  balanced : EqualMass choice weight
  close : Packet.Close record δ

end MRField.Sites
#print axioms MRField.Sites.Slice.preimage
#print axioms MRField.Sites.Slice.close_equiv
