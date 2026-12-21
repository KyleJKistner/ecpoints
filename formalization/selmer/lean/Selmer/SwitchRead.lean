import Selmer.SwitchSubstitution
import Selmer.SwitchPrefix
/-!
# Evaluation in a selected set of switch directions

The prefix coordinates are allowed to have nonzero cross products.
The target coefficient module may use different linear coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Boundary ContinuousFibre Matrix
variable {R C k ι I V Γ S : Type*} [CommRing R] [CommRing C] [Field k]
  {p : ℕ} [NeZero p] [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module C V] [Group Γ]
  (φ : R →+* C) (t : ι → C) (sq : ∀ i, t i ^ 2 = 0) (hp : (p : C) = 0)

def readAt : GroupRing R (Switches ι p) →+* C :=
  evalOver φ («prefix» t sq hp)

@[simp] theorem readAt_gen (i : ι) :
    readAt φ t sq hp (generator R p i) = 1 + t i := by
  rw [readAt,generator,evalOver_gen,prefix_gen]

theorem readAt_residue (red : C →+* k) (ρ : R →+* k)
    (h : ∀ x, red (φ x) = ρ x) :
    red.comp (readAt φ t sq hp) = residue (Switches ι p) ρ := by
  apply evalOver_residue φ _ red ρ h
  apply prefix_residue
  intro i
  have e := congrArg red (sq i)
  rw [map_pow,map_zero,pow_two] at e
  exact (mul_eq_zero.mp e).elim id id

theorem readAt_star [StarRing R] [StarRing C] (hf : ∀ x, φ (star x) = star (φ x))
    (neg : ∀ i, star (t i) = -t i) (x : GroupRing R (Switches ι p)) :
    readAt φ t sq hp (star x) = star (readAt φ t sq hp x) :=
  evalOver_star φ _ hf (prefix_star t sq hp neg) x

variable (w : (I → C) ≃ₗ[C] V)
abbrev readVector : (I → GroupRing R (Switches ι p)) →+ V :=
  w.toLinearMap.toAddMonoidHom.comp (vectorOver φ («prefix» t sq hp))

variable {a : Γ →* Matrix I I R} {ν : Γ →* Switches ι p}
  {A : Sites Γ S} {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  {L : Γ →* Module.End C V} {F : Diagram A (universal a ν) N O} {H : Diagram A L N O}

theorem readAt_change
    (action : ∀ g x, w (specializedOver a ν φ («prefix» t sq hp) g x) = L g (w x))
    (one : ∀ v x, x ∈ (F.pos v).u1 →
      (fun g => readVector φ t sq hp w (x g)) ∈ (H.pos v).u1)
    (two : ∀ v z, z ∈ (F.pos v).u2 →
      (fun g h => readVector φ t sq hp w (z g h)) ∈ (H.pos v).u2) :
    FibreMorphism.Data F H (readAt φ t sq hp) (readVector φ t sq hp w) where
  smul r x := by
    change w (vectorOver φ («prefix» t sq hp) (r • x)) = readAt φ t sq hp r • w (vectorOver φ («prefix» t sq hp) x)
    rw [vectorOver_smul,map_smul]
    rfl
  act g x := by
    change w (vectorOver φ («prefix» t sq hp) (universal a ν g x)) =
      L g (w (vectorOver φ («prefix» t sq hp) x))
    rw [actionOver,action]
  reduce₁ := one
  reduce₂ := two

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.readAt_gen
#print axioms Selmer.SwitchRing.readAt_residue
#print axioms Selmer.SwitchRing.readAt_star
#print axioms Selmer.SwitchRing.readAt_change
