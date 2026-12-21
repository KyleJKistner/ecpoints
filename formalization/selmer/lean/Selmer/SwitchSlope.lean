import Selmer.SwitchRead
import Selmer.SwitchSigned
import Selmer.SwitchJetVector

/-!
# The inverse twist in the enlarged representation

The direction for a new switch is read from a single exponent with a
minus sign. All older directions can remain active in the constant ring.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing
open Matrix DualNumber TrivSqZeroExt Frobenius
open scoped Selmer.Pairing

variable {R C I Γ Λ ι κ : Type*} [CommRing R] [CommRing C] [StarRing C]
  [Fintype I] [DecidableEq I] [Fintype ι] [Group Γ] [Group Λ]
  {p : ℕ} [NeZero p] (a : Γ →* Matrix I I R) (ν : Γ →* Switches ι p)
  (β : R →+* C) (t : ι → C[ε]) (sq : ∀ i, t i ^ 2 = 0) (hp : (p : C[ε]) = 0)
  {f : Translation.Form C (I → C)} (c : Cochain f Λ κ) (d : Boundary.Direction Λ C)
  (π : Γ →* Λ)

theorem signed_action (h : ι) (eps : t h = ε) (other : ∀ i, i ≠ h → (t i).snd = 0)
    (η : Γ → Fin p) (inverse : ∀ g, (ν g).toAdd h = -η g)
    (dir : ∀ g, d.ψ (π g) = ((η g).val : C))
    (base : ∀ g x, c.L (π g) x = («prefix» t sq hp (ν g)).fst • ((a g).map β *ᵥ x))
    (g : Γ) (x : I → C[ε]) :
    flow C I (specializedOver a ν ((algebraMap C C[ε]).comp β) («prefix» t sq hp) g x) =
      (Jet.L c d).comp π g (flow C I x) := by
  refine flow_twist_comp (β.mapMatrix.toMonoidHom.comp a) c d
    ((«prefix» t sq hp).comp ν) π base ?_ g x
  intro z
  rw [dir]
  exact prefix_signed t sq hp h eps other (ν z) (η z) (inverse z)

end Selmer.SwitchRing

#print axioms Selmer.SwitchRing.signed_action
