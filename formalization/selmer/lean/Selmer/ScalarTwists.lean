import Selmer.SwitchIntegral

/-!
# Twisting one divisible representation and its finite layers

An integral character gives the new action. Reduction modulo the given
level determines the finite action. The residual torsion is unchanged.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Matrix Normalize Primitive

variable {R G Γ I J Y W k : Type*} [CommRing R] [CommGroup G] [Group Γ]
  [Fintype I] [DecidableEq I] [CommRing J] [AddCommGroup Y] [Module J Y]
  [Field k] [AddCommGroup W] [Module k W]
  {a : Γ →* Matrix I I R} {ν : Γ →* G} {L₀ : Γ →* Module.End k W}
  {π : J} {m : ℕ} {fJ : J →+* R} {N : Γ → Filter Γ}

structure Layers (a : Γ →* Matrix I I R) (ν : Γ →* G)
    (L₀ : Γ →* Module.End k W) (N : Γ → Filter Γ)
    (π : J) (m : ℕ) (fJ : J →+* R) (Y : Type*) [AddCommGroup Y] [Module J Y] where
  action : Γ →* Module.End J Y
  seq : GlobalTorsion.Sequence fJ (π ^ m) (specialized a ν 1) action
  orbits : GlobalTorsion.Orbits action N
  primary : ∀ y : Y, ∃ n : ℕ, π ^ n • y = 0
  i : W →+ Y
  inj : Function.Injective i
  act : ∀ g w, i (L₀ g w) = action g (i w)
  tors : ∀ y, π • y = 0 ↔ ∃ w, i w = y

namespace Layers
variable (D : Layers a ν L₀ N π m fJ Y) (ψ : G →* J)

def twisted : Γ →* Module.End J Y where
  toFun g := ψ (ν g) • D.action g
  map_one' := by rw [map_one,map_one,one_smul,map_one]
  map_mul' g h := by
    apply LinearMap.ext
    intro y
    change ψ (ν (g*h)) • D.action (g*h) y =
      ψ (ν g) • D.action g (ψ (ν h) • D.action h y)
    rw [map_mul,map_mul,map_mul,Module.End.mul_apply,map_smul,MulAction.mul_smul]

theorem continuous (lc : LC₁ N ν) : GlobalTorsion.Orbits (D.twisted ψ) N := by
  intro y g
  apply ((lc g).and (D.orbits y g)).mono
  intro h e
  change ν h = ν g ∧ D.action h y = D.action g y at e
  change ψ (ν h) • D.action h y = ψ (ν g) • D.action g y
  rw [e.1,e.2]

def sequence (χ : G →* R) (lift : ∀ s, fJ (ψ s) = χ s) :
    GlobalTorsion.Sequence fJ (π ^ m) (specialized a ν χ) (D.twisted ψ) where
  i := D.seq.i
  injective := D.seq.injective
  equivariant g x := by
    have e : specialized a ν χ g x = fJ (ψ (ν g)) • specialized a ν 1 g x := by
      change χ (ν g) • (a g *ᵥ x) = fJ (ψ (ν g)) • ((1 : R) • (a g *ᵥ x))
      rw [lift,one_smul]
    rw [e,D.seq.scalar,D.seq.equivariant]
    rfl
  scalar := D.seq.scalar
  exactness := D.seq.exactness
  divide := D.seq.divide

theorem residual (low : ∀ s, ∃ t, ψ s - 1 = t * π) (g : Γ) (w : W) :
    D.i (L₀ g w) = D.twisted ψ g (D.i w) := by
  obtain ⟨t,ht⟩ := low (ν g)
  have kill := (D.tors (D.i (L₀ g w))).mpr ⟨_,rfl⟩
  change D.i (L₀ g w) = ψ (ν g) • D.action g (D.i w)
  rw [← D.act,← sub_eq_zero,← neg_sub,neg_eq_zero,← one_smul J (D.i (L₀ g w))]
  simp only [one_smul]
  have h : (ψ (ν g) - 1) • D.i (L₀ g w) = 0 := by rw [ht,MulAction.mul_smul,kill,smul_zero]
  rwa [sub_smul,one_smul] at h

theorem silent {H : Type*} [Group H] (j : H →* Γ)
    (low : ∀ s, ∃ t, ψ s - 1 = t * π)
    (fixed : ∀ x, (∀ g, L₀ (j g) x = x) → x = 0) :
    ∀ y, (∀ g, D.twisted ψ (j g) y = y) → y = 0 :=
  fixed_of_residue (L := (D.twisted ψ).comp j) (L₀ := L₀.comp j)
    fixed D.primary D.i D.inj (fun g => D.residual ψ low (j g)) (fun y => (D.tors y).mp)

theorem unchanged {H : Type*} [Group H] (j : H →* Γ) (h : ∀ g, ν (j g) = 1) :
    D.action.comp j = (D.twisted ψ).comp j := by
  apply MonoidHom.ext
  intro g
  change D.action (j g) = ψ (ν (j g)) • D.action (j g)
  rw [h,map_one,one_smul]

end Layers

theorem character_lift {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : J} (root : u ^ p = 1) (f : J →+* R) (e : ι → Fin p) (g : Switches ι p) :
    f (character root e g) =
    character (show f u ^ p = 1 by rw [← map_pow,root,map_one]) e g := map_pow f u _

theorem character_low {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : J} (root : u ^ p = 1) (diff : u - 1 = π) (e : ι → Fin p)
    (g : Switches ι p) : ∃ t, character root e g - 1 = t * π := by
  suffices h : ∀ n : ℕ, ∃ t, u ^ n - 1 = t * π from h _
  intro n
  induction n with
  | zero => exact ⟨0,by rw [pow_zero,sub_self,zero_mul]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨u ^ n + z,?_⟩
    rw [pow_succ,add_mul,← hz,← diff,mul_sub,mul_one]
    abel

end Selmer.SwitchRing
#print axioms Selmer.SwitchRing.Layers.sequence
#print axioms Selmer.SwitchRing.Layers.residual
#print axioms Selmer.SwitchRing.Layers.silent
#print axioms Selmer.SwitchRing.character_low
