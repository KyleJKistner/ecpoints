import Bridge.TowerTests

/-!
# Vanishing of all local twists at a quiet site

A character trivial on the residue field leaves the first kernel
unchanged even if its local value in the coefficient ring is nontrivial.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Global.TowerTests
open Selmer Primitive ContinuousFibre FibreSubgroup KummerControl KummerPreimage
open SwitchRing Filter Tower

variable {R ι Γ I k W : Type*} [CommRing R] {p : ℕ} [NeZero p] [Group Γ]
  [Fintype I] [DecidableEq I] [Field k] [AddCommGroup W] [Module k W]
  {a : Γ →* Matrix I I R} {ν : Γ →* Switches ι p} {L₀ : Γ →* Module.End k W}
  {N : Γ → Filter Γ} {J U E : Type} [CommRing J] [AddCommGroup U] [Module J U]
  [AddCommGroup E] {π : J} {m : ℕ} {L : Γ →* Module.End J U} {M : Γ →* AddMonoid.End E}
  {Z : Tower π L N M} (c : Z.Compatible)
  (B : Level π m L (specialized a ν 1)) (B₀ : Level π 1 L L₀)
  (ψ : Switches ι p →* J) (low : ∀ g, ∃ t, ψ g - 1 = t * π)

local notation "Δ" => geometricLayers c B B₀
local notation "H" => Layers.twisted (Δ) ψ

def first : GlobalTorsion.Sequence B₀.ρ π L₀ (H) where
  i := (Δ).i
  injective := (Δ).inj
  equivariant := (Δ).residual ψ low
  scalar := (torsionSequence c B₀).scalar
  exactness := (Δ).tors
  divide := by simpa only [pow_one] using primary_divide c 1

include low in
theorem all_zero {D : Type*} [Group D] (j : D →* Γ) {O : D → Filter D}
    (lc : LC₁ N ν) (cont : ∀ g, Tendsto j (O g) (N (j g)))
    (comp : Wild.Compact O) (h : Subsingleton (ResidualRows.PlaceH1 (L₀.comp j) O))
    (x : H1 ((H).comp j) O) : x = 0 :=
  vanish ((first c B B₀ ψ low).restrict j) comp (Δ).primary
    (fun y g => (cont g).eventually ((Δ).continuous ψ lc y (j g))) h x

end ECPoints.Global.TowerTests

#print axioms ECPoints.Global.TowerTests.first
#print axioms ECPoints.Global.TowerTests.all_zero
