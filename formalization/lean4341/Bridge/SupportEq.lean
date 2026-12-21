import Bridge.SupportWitness

/-!
# Transport over an equality of old sites with topology

Package the dependent topology and sites together to compare the
projection model of the retained sites with the arithmetic model.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500

namespace ECPoints.Global.Support
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization ScalarRealization.Compact Subcomplex
open Function Module Representation ECPoints.Local.Unramified
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open SylowPower
open scoped Topology
attribute [local instance] factInterp

variable {Γ Ω S T : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group Ω] [TopologicalSpace Ω] [IsTopologicalGroup Ω]
  {A : Sites Γ T} [∀ v, TopologicalSpace (A.D v)] [∀ v, IsTopologicalGroup (A.D v)]
  {π : Γ →* Ω} (R : Support A π S) [Fintype T]
  {p : Nat.Primes} {Q : Type} [Group Q] [Finite Q] (φ : Ω →* Q) (P : Sylow p Q)
  {χ : Ω →* ZMod p} (lc : IsLocallyConstant φ) (sur : Surjective φ)
local notation "k" => ZMod p
local notation "X" => Q ⧸ (P : Subgroup Q)

abbrev TopSites (Ω S : Type) [Group Ω] := Σ B : Sites Ω S, ∀ v, TopologicalSpace (B.D v)

abbrev topSites : TopSites Ω S := ⟨R.sites,fun _ => inferInstance⟩

namespace Witness

variable {R φ P lc sur} (D : Witness R φ P lc sur χ)
  {V : Type} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  {μ : Representation (ZMod p) Ω V}
  [Fintype (Q ⧸ (P : Subgroup Q))]
  [∀ v, CompactSpace (A.D v)] [∀ v, TotallyDisconnectedSpace (A.D v)]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)] {f : Translation.Form (ZMod p) V}
  (hχ : φ.ker ≤ χ.ker)
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)

include D hχ pair in
theorem raw_eq {A₀ : Sites Ω S} [τ : ∀ v, TopologicalSpace (A₀.D v)]
    (e : topSites R = ⟨A₀,τ⟩)
    (G : Diagram A₀ μ (𝓝) (fun _ => 𝓝))
    (hm : φ.ker ≤ μ.ker) (dim : finrank k V = 2) (odd : (2:k) ≠ 0) :
    InjectivePower φ P G lc s := by
  obtain ⟨rfl,h⟩ := Sigma.mk.inj e
  obtain rfl := eq_of_heq h
  exact D.raw G hχ s B pair hm dim odd

end Witness
end ECPoints.Global.Support

#print axioms ECPoints.Global.Support.Witness.raw_eq
