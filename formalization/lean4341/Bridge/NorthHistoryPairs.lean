import Bridge.NorthHistoryDirections

/-!
# Old action coordinates for arbitrary admissible switch pairs

Only the members of T are recorded. In particular no label of the
auxiliary first prime is recorded when T is empty.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6500
namespace ECPoints.Global.NorthBridge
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

open Selmer.ContinuousFibre
open ECPoints.Curve ECPoints.Global.NorthBridge Selmer.ResidualRows
open Selmer.Frobenius DualNumber TrivSqZeroExt
open scoped Selmer.Pairing ECPoints.Tate

open Selmer.ProjectiveTables ScalarRealization.Compact
attribute [local instance] JetRing.finite TraceExtension.dual_finite



open ECPoints.Global.Prime Selmer.SwitchRing.Frame.Arithmetic Signed
open Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix
attribute [local instance] jet_free jet_finite

open ECPoints.Global.Prime.Excision


open Marked.FieldModel Additive

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {ι : Type}


namespace Pairs.Window
open PrimeSwitch

variable {t : Set Nat.Primes} (B : Pairs E p t ι) (j : ι)

variable [Nontrivial ι] (T : Set ι) (hj : j ∉ T)

theorem first_old (a : T) : (B.first a.val).q ∈ (at_indices B j T hj).base :=
  Or.inr (Or.inr ⟨a.val,a.property,Or.inl rfl⟩)

theorem second_old (a : T) : (B.second a.val).q ∈ (at_indices B j T hj).base :=
  Or.inr (Or.inr ⟨a.val,a.property,Or.inr rfl⟩)

def earlierCharacter (a : T) :=
  (B.second a.val).restrict (second_old B j T hj a) -
    (B.first a.val).restrict (first_old B j T hj a)

theorem earlier_lc (a : T) :
    LC₁ (𝓝) (fun g => earlierCharacter B j T hj a (ofMul g)) := by
  intro g
  refine (((B.second a.val).restrict_lc (second_old B j T hj a) g).and
    ((B.first a.val).restrict_lc (first_old B j T hj a) g)).mono fun h e => ?_
  exact congrArg₂ (· - ·) e.1 e.2

theorem earlier_π (a : T) (g : North.GQ) :
    earlierCharacter B j T hj a (ofMul (π (at_indices B j T hj).base g)) =
      (B.second a.val).character (ofMul g) - (B.first a.val).character (ofMul g) := by
  rw [earlierCharacter,AddMonoidHom.sub_apply,Mark.Data.restrict,Mark.Data.restrict,
    Mark.etaAt_π,Mark.etaAt_π]
  rfl

variable [Fintype ι] (α : Additive North.GQ →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => α (ofMul g)))
  (C : Pairs E p (PrimeSwitch.retained p α E) ι) (r : ι)

local notation "pos₀" => at_switch j T hj α lc C r

theorem earlier_agrees (a : T) (g : North.GQ) :
    earlierCharacter C j T hj a (ofMul (π (at_indices C j T hj).base g)) =
      (PrimeSwitch.input α lc C r).ψ a.val
        (ofMul (π (PrimeSwitch.input α lc C r).s g)) :=
  (earlier_π C j T hj a g).trans
    (DFunLike.congr_fun (PrimeSwitch.shift_eq α C a.val) (ofMul g)).symm

variable [DecidableEq ι] (K : Coef.Model p.val p.val) {R : Type}
  [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  (σ : R →ₐ[ZMod p] ZMod p) (u : ι → R[ε]) (sq : ∀ a, u a ^ 2 = 0)
  (ch : (p.val : R[ε]) = 0) (neg : ∀ a, star (u a).fst = -(u a).fst)
  (off : ∀ a, a ∉ T → (u a).fst = 0)

local notation "supp₀" => allowed j T hj α lc C r u off

def directions : Prefix.Action.Directions
    ((pos₀).action σ u sq ch neg (supp₀) K) T :=
  SwitchInput.Position.directions u sq ch T (pos₀) K σ neg (supp₀)
    (earlierCharacter C j T hj) off (earlier_lc C j T hj) (earlier_agrees j T hj α lc C r)

end Pairs.Window
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.Pairs.Window.earlier_agrees
#print axioms ECPoints.Global.NorthBridge.Pairs.Window.directions
