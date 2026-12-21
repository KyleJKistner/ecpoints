import Bridge.PrimeHistoryField

/-!
# Absolute field consequences of the actual old recording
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



variable (U : Finset A.earlier) {T : Type} (L : Directions B T)

local notation "m" => observation B odd nil short x U L

variable [Fintype d] [Finite T]


abbrev sampling :=
  Marked.FieldModel.choose (m).π (m).onto (observation_lc B odd nil short x U L)

local notation "F₀" => sampling B odd nil short x U L

omit [Fintype d] [Finite T] in
theorem capture (g h : GKS (supQ A.earlier)) (he : (m).π g = (m).π h) :
    B.α g = B.α h ∧ ∀ i, L.ψ i (.ofMul g) = L.ψ i (.ofMul h) := by
  have eq : History.coordinates B.α L.ψ g = History.coordinates B.α L.ψ h :=
    congrArg (m).projected he
  exact ⟨History.head_action _ _ eq,History.head_characters _ _ eq⟩

theorem field_bound :
    finrank ℚ (F₀).K ≤ Nat.card (History.LinearGroup p) * p.val ^ Nat.card T *
      Nat.card R ^ (2 * Nat.card d + Nat.card d ^ 2) :=
  (History.field_degree (F₀)).trans_le (observation_degree B odd nil short x U L)

theorem field_contains : (tateRoot p.val : ℂ) ∈ (F₀).K := by
  apply History.contains_roots (F₀) A.hp
  intro g h e
  rw [← L.det,← L.det,(capture B odd nil short x U L g h e).1]

theorem field_unramified (q : Nat.Primes) (hq : q ∉ A.earlier)
    (i : qbar →+* Qpbar q) (g : GQp q) (hg : g ∈ North.inertia q) :
    resQ i g ∈ GK (F₀).K :=
  History.unramified (F₀) q hq i g hg

end Action
end Prefix
end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.capture
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.field_bound
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.field_contains
#print axioms ECPoints.Global.Prime.Excision.Prefix.Action.field_unramified
