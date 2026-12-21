import Bridge.PrimeHistoryHead

/-!
# Degree bound for the old action and old columns

The bound uses only the number of old directions, the coefficient
ring and the residual dimension. No size parameter of the marked
enlargement or ambient support occurs.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre
open Selmer.ResidualRows
open Selmer.Frobenius

open Selmer.LocalQuotient Selmer.ActionSwitch
open Selmer.KummerAction Selmer.OldPrimes
open ECPoints.Curve ECPoints.Global.NorthBridge
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open scoped ECPoints.Tate

namespace Prefix
open Selmer.ProjectiveTables Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix

open Marked.FieldModel

variable {p : Nat.Primes} {s : Set Nat.Primes} {M : Marks s}


variable {A : Stage p M} {R : Type}
  [CommRing R] [Algebra (ZMod p) R] [StarRing R]
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {ν : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  {G : Diagram (sites point M) ν (𝓝) (fun _ => 𝓝)} {σ : R →ₐ[ZMod p] ZMod p}

namespace Action

variable (B : Action point A G σ) [Finite R] [FiniteDimensional (ZMod p) R]
  (odd : 2 < p.val) {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)
  (short : Constants.Short G (form (ZMod p)) (character (A.keep A.hp)))
  {d : Type} (x : OldContinuous.Columns B.diagram d)



structure Directions (B : Action point A G σ) (T : Type) where
  ψ : T → Additive (GKS (supQ A.earlier)) →+ Fin p.val
  lc : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g))
  det : ∀ g, LinearMap.det (B.α g) = character A.hp g
  acts : ∀ g h, History.coordinates B.α ψ g = History.coordinates B.α ψ h →
    B.β g = B.β h

variable (U : Finset A.earlier) {T : Type} (L : Directions B T)

abbrev header := History.coordinates B.α L.ψ

omit [Finite R] [FiniteDimensional (ZMod p) R] [StarRing (ZMod p)] [TrivialStar (ZMod p)] in
theorem header_lc [Finite T] : LC₁ (𝓝) (header B L) :=
  History.head_lc _ _ B.base.act L.lc

omit [Finite R] [FiniteDimensional (ZMod p) R] [StarRing (ZMod p)] [TrivialStar (ZMod p)] in
theorem header_scale (g h : GKS (supQ A.earlier))
    (he : header B L g = header B L h) :
    line A.hp R g = line A.hp R h := by
  have eq : character A.hp g = character A.hp h :=
    (L.det g).symm.trans ((congrArg LinearMap.det
      (History.head_action B.α L.ψ he)).trans (L.det h))
  exact congrArg (algebraMap (ZMod p) R) eq

local notation "cc" => cyclo (A := A) (R := R)
local notation "DD" => continuous_data B nil short

abbrev observation :=
  History.oldRecord A.marks A.hp odd B.diagram cc DD x U
    (header B L) L.acts (header_scale B L)

local notation "m" => observation B odd nil short x U L

variable [Fintype d] [Finite T]

theorem observation_lc : LC₁ (𝓝) (m).π :=
  History.old_lc A.marks A.hp odd B.diagram cc DD x U
    (header B L) L.acts (header_scale B L) (header_lc B L)

theorem observation_finite : Finite (m).Q :=
  History.old_finite A.marks A.hp odd B.diagram cc DD x U
    (header B L) L.acts (header_scale B L)

theorem observation_degree :
    Nat.card (m).Q ≤ Nat.card (History.LinearGroup p) * p.val ^ Nat.card T *
      Nat.card R ^ (2 * Nat.card d + Nat.card d ^ 2) :=
  History.degree_formula p T d R (History.old_bound A.marks A.hp odd B.diagram cc DD x U
    (header B L) L.acts (header_scale B L))

omit [Fintype d] [Finite T] in
theorem observation_action (g : GKS (supQ A.earlier)) :
    ((m).projected ((m).π g)).1.val = B.α g := rfl

omit [Fintype d] [Finite T] in
theorem observation_direction (g : GKS (supQ A.earlier)) (i : T) :
    ((m).projected ((m).π g)).2.toAdd i = -(L.ψ i (.ofMul g)) := rfl

end Action
end Prefix
end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.observation_lc
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.observation_finite
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.observation_degree
