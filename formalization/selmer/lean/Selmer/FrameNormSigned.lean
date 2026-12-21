import Selmer.FrameCoefficient
import Selmer.FramePresentations
import Selmer.FrameOrbit
import Selmer.FrameMultiplier
import Selmer.FrameTateDomain
import Selmer.FrameFixed

/-!
# Simultaneous presentation from an untwisted group of points

The scalar character, two lattices, signed columns and rotation on zero-sum
tuples are constructed here. The specialization formula is stated on each
coordinate of each primary point and compared with permutation pullback.
The final Selmer conclusion in Presentations requires local comparisons
in the constructed frame and two residual cup tests.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.SwitchRing.Frame.Arithmetic
open Matrix Normalize KummerPreimage KummerPreimage.Tower Primitive Additive

variable {J k E : Type} [CommRing J] [StarRing J] [Field k] [Finite k] [AddCommGroup E]
  {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
  {p m : ℕ} [NeZero p] (C : Cyclo.Data J k p) (hm : 0 < m)
  {R : Type*} [CommRing R] {N : Γ → Filter Γ} {ρ₀ : R →+* k} {H₀ : Γ →* AddMonoid.End E}
  (D₀ : TateData p ρ₀ H₀ N) (complete : Complete C.π)
  (dR : Γ →* R) (χ : Additive Γ →+ Fin p) (ψ : ι → Additive Γ →+ Fin p)
  (lc : LC₁ N (fun g => χ (ofMul g)))

section
variable {A : Type} [AddCommGroup A] [Module C.order A] (U : Augment C E A)
  (a : Γ →* Matrix Two Two J) (e : (Two → J) ≃ₗ[J] (U.plain D₀ complete).T)
  (act : ∀ g x, e (a g *ᵥ x) = (pointData (U.plain D₀ complete) χ lc).action g (e x))

def TupleTransport : Prop :=
  let c := (pointData (U.plain D₀ complete) χ lc).frameAt_compatible e a act
  ∀ (t : ι → Fin p) (j : ℕ) (g : Γ) (x : primaryGroup c),
    let y := ((geometricLayers c (atLevel C a (ν ψ) j)
      (atResidue C a)).twisted (character C.root t) g x).val
    (∀ i, U.coord y i = H₀ g (U.coord x.val (i - total χ ψ t (ofMul g)))) ∧
    ∀ {X : Type} [Fintype X] [MulAction Γ X] (x₀ : X)
      (trans : ∀ z, ∃ h : Γ, h • x₀ = z)
      (stable : ∀ h : Γ, h • x₀ = x₀ ↔ total χ ψ t (ofMul h) = 0)
      (onto : Function.Surjective (total χ ψ t)),
      let q := orbitIndex (total χ ψ t) x₀ trans stable onto
      U.decode q y = orbitAction X H₀ g (U.decode q x.val)

theorem transport : TupleTransport C D₀ complete χ ψ lc U a e act := by
  intro t j g x y
  refine ⟨U.coordinate_total D₀ complete χ lc ψ t a e act j g x,?_⟩
  intro X ft ac x₀ trans stable onto
  exact U.orbit_total χ x₀ trans D₀ complete lc ψ t stable onto a e act j g x

end

variable [StarRing k] [TrivialStar k] {r : ℕ} (bound : m ≤ (p-1)*r)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 5000 in
theorem norm_family (P : D₀.WeilLevels dR) :
    letI := tupleModule C D₀.prime E
    let U := tupleModel C D₀.prime E
    let D := pointData (U.plain D₀ complete) χ lc
    let f := D₀.coefficient C complete
    let a := baseline C χ (baseMatrices D₀.action D₀.basis f)
    (∀ e act, TupleTransport C D₀ complete χ ψ lc U a e act) ∧
    Presentations C hm D₀.basis D₀.action dR f χ ψ D (U.columns D₀ complete) bound
      (D₀.multiplier C f r dR) (D₀.multiplier_reduce C f r dR bound) := by
  letI := tupleModule C D₀.prime E
  intro U D f a
  letI := D₀.domain
  refine ⟨transport C D₀ complete χ ψ lc U a,?_⟩
  exact presentations_of_columns C hm D₀.basis D₀.action dR f χ ψ D
    (U.columns D₀ complete) bound (D₀.multiplier C f r dR)
    (D₀.multiplier_reduce C f r dR bound)
    P.integral P.alternating P.nonzero P.equivariant (D₀.star_fixed C f)
    (U.first_columns D₀ complete) (U.signed_columns D₀ complete f χ lc)
    (D₀.multiplier_lc C f r dR (P.lc_multiplier r))

end Selmer.SwitchRing.Frame.Arithmetic

#print axioms Selmer.SwitchRing.Frame.Arithmetic.transport
#print axioms Selmer.SwitchRing.Frame.Arithmetic.norm_family
