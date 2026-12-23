import MRField.FixedFibre

/-! # Conditioning a balanced prime sample on a restriction over the fixed field -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace MRField.Sites
open Detection Function
open scoped Classical BigOperators
variable {G Γ D : Type} [Group G] [Group Γ] [Group D] {π : G →* Γ} {f : Γ →* D}
    {X Y Ω : Type} {δ c : ℝ}

namespace Slice
variable [Fintype Ω] [Fintype Y] [Fintype X] [Nonempty X] [Finite Γ]
  (H : Subgroup Γ) [Fintype H]
  {pick : Ω → Y} {R : Y → Prop} [DecidablePred R]
  (e : {y // R y} ≃ X) (hk : f.ker ≤ H)
  {B : Set D} {u : Ω → H} {g : Ω → G} {good : X → G → Prop}

include hk in
theorem condition (balanced : EqualMass pick c)
    (restriction : ∀ z, R (pick z) ↔ f (u z).val ∈ B)
    (equal : ∀ z, (u z).val = π (g z))
    (near : Near u δ)
    (valid : ∀ z : {z // R (pick z)}, good (e ⟨pick z.val,z.prop⟩) (g z.val)) :
    Nonempty (SampleLaw π f δ good) := by
  let Z := {z // R (pick z)}
  let read (z : Z) : {a : H // f a.val ∈ B} :=
    ⟨u z.val,(restriction _).mp z.prop⟩
  have mass := (balanced.restrict R).equiv e
  have : Nonempty Z := by
    obtain ⟨z,_⟩ := mass.onto (Classical.choice (inferInstance : Nonempty X))
    exact ⟨z⟩
  let _ : Fintype Γ := Fintype.ofFinite _
  have hc : Packet.Close read δ :=
    Packet.conditional near restriction (fun _ => rfl)
  exact ⟨{
    Ω := Z
    choice := e ∘ filterMap pick R
    element := fun z => g z.val
    represents := valid
    U := values H f B
    record := index H f B hk ∘ read
    agrees := fun z => equal z.val
    weight := c
    balanced := mass
    close := close_equiv hc (index H f B hk) }⟩

end Slice
end MRField.Sites
#print axioms MRField.Sites.Slice.condition
