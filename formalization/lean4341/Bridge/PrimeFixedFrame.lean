import Bridge.PrimeFixedImage
import Bridge.PrimeFixedRestrict
import Bridge.PrimeOldPrimitive
import Selmer.FrameReduction

/-!
# Active-place compatibility of the frame reading

The comparison on local generators follows from the equivariance of the
single universal reading and the triviality of the switches. Even the
residual action need not be presented using the old sites.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision.Read
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

attribute [local instance] Site.grp Site.top Site.cont Site.sep
open Selmer.ContinuousFibre
open ECPoints.Curve ECPoints.Global.NorthBridge Selmer.ResidualRows
open Selmer.Frobenius DualNumber TrivSqZeroExt
open scoped Selmer.Pairing ECPoints.Tate

open Selmer.ProjectiveTables ScalarRealization.Compact
attribute [local instance] JetRing.finite TraceExtension.dual_finite



open Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix
attribute [local instance] jet_free jet_finite

section Active
variable {k A R I ι Γ : Type*} [Field k] [CommRing A] [CommRing R] [Algebra k R] [Group Γ]
  {p : ℕ} [NeZero p] [Fintype ι] [DecidableEq ι]
  (ρ : A →+* k) (t : ι → R[ε]) (sq : ∀ i, t i ^ 2 = 0) (hp : (p : R[ε]) = 0)

theorem lift_generator (onto : Surjective (red (I := I) (ι := ι) (p := p) ρ)) (x : I → k) :
    ∃ y : I → A, red ρ (embed (Switches ι p) y) = x := by
  obtain ⟨z,rfl⟩ := onto x
  refine ⟨vector 1 z,?_⟩
  exact funext fun j => congrArg ρ (eval_scalar (1 : Switches ι p →* A) (SwitchRing.eval 1 (z j)))

variable [Fintype I] [DecidableEq I] {S : Type*} {P : Sites Γ S} {N : Γ → Filter Γ}
  {O : ∀ v, P.D v → Filter (P.D v)}
  {a : Γ →* Matrix I I A} {ν : Γ →* Switches ι p}
  {μ : Γ →* Module.End k (I → k)} (G : Diagram P μ N O)
  {κ : Γ →* Module.End R[ε] (Jet.V R (I → R))}

theorem fixed_large (onto : Surjective (red (I := I) (ι := ι) (p := p) ρ))
    (res : ∀ g x, red ρ (universal a ν g x) = μ g (red ρ x))
    (equiv : ∀ g x, vec ρ t sq hp (universal a ν g x) = κ g (vec ρ t sq hp x))
    (fixed : ∀ v, (∀ g, ν (P.loc v g) = 1) ∨ G.pos v = Positive.silent _ _) :
    Constants.Fixed G (sectionJet k R) κ := by
  intro v
  rcases fixed v with h | h
  · left
    intro g x
    obtain ⟨y,rfl⟩ := lift_generator ρ onto x
    rw [← res,← generators ρ t sq hp y,← equiv,← embed_action (P.loc v g) (h g),
      generators]
  · exact Or.inr h

end Active

section Frame
variable (p : Nat.Primes) {R : Type*} [CommRing R] [Algebra (ZMod p) R] [StarRing R]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]

omit [TrivialStar (ZMod p)] in
theorem frame_nd (x : Leaf p) (h : ∀ y, (form (ZMod p)).pair x y = 0) : x = 0 := by
  have a := h (Pi.single 1 1)
  have b := h (Pi.single 0 1)
  simp [form] at a b
  funext j
  fin_cases j
  · exact a
  · exact b

theorem frame_pair (x y : Leaf p) : algebraMap (ZMod p) R ((form (ZMod p)).pair x y) =
    (form R).pair (inc (ZMod p) R x) (inc (ZMod p) R y) := by
  let m := algebraMap (ZMod p) R
  change m (x 0 * star (y 1) - x 1 * star (y 0)) =
    m (x 0) * star (m (y 1)) - m (x 1) * star (m (y 0))
  simp only [m,star_trivial,map_sub,map_mul,star_scalar]

end Frame

end ECPoints.Global.Prime.Excision.Read

#print axioms ECPoints.Global.Prime.Excision.Read.fixed_large
#print axioms ECPoints.Global.Prime.Excision.Read.frame_nd
#print axioms ECPoints.Global.Prime.Excision.Read.frame_pair
