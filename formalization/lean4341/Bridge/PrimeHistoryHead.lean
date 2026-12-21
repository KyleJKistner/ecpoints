import Bridge.PrimeHistoryAction
import Bridge.NorthPrefixAction

/-!
# Recording the residual plane and only the old switch characters
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.History
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}

open Selmer.Bar Selmer.Frobenius
open ECPoints.Global.NorthBridge
open ECPoints.Global.Prime.Excision.Marked Marked.FieldModel

open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open ECPoints.Curve
open scoped ECPoints.Tate

abbrev LinearGroup (p : Nat.Primes) := (Module.End (ZMod p) (Leaf p))ˣ
abbrev Coordinates (p : Nat.Primes) (T : Type*) := LinearGroup p × Switches T p.val

variable {Γ T : Type*} [Group Γ]
  (α : Γ →* Module.End (ZMod p) (Leaf p)) (ψ : T → Additive Γ →+ Fin p.val)

def coordinates : Γ →* Coordinates p T := α.toHomUnits.prod (ν ψ)

theorem head_action {g h : Γ} (he : coordinates α ψ g = coordinates α ψ h) :
    α g = α h :=
  congrArg (fun y : Coordinates p T => y.1.val) he

theorem head_characters {g h : Γ} (he : coordinates α ψ g = coordinates α ψ h) (j : T) :
    ψ j (Additive.ofMul g) = ψ j (Additive.ofMul h) :=
  neg_injective (congrArg (fun y : Coordinates p T => y.2.toAdd j) he)

variable [Finite T]

theorem head_lc {N : Γ → Filter Γ} (ha : LC₁ N α)
    (hc : ∀ i, LC₁ N (fun g => ψ i (Additive.ofMul g))) :
    LC₁ N (coordinates α ψ) := by
  intro g
  refine ((ha g).and (Filter.eventually_all.mpr (fun i => hc i g))).mono fun h e =>
    Prod.ext (Units.ext e.1) ?_
  apply Multiplicative.toAdd.injective
  exact funext fun j => congrArg Neg.neg (e.2 j)

instance finite_gl (p : Nat.Primes) : Finite (LinearGroup p) := by
  let : Finite (Module.End (ZMod p) (Leaf p)) := Finite.of_injective
    (fun a : Module.End (ZMod p) (Leaf p) => (a : Leaf p → Leaf p)) DFunLike.coe_injective
  exact Finite.of_injective Units.val (fun _ _ => Units.ext)

theorem card_coordinates (p : Nat.Primes) (T : Type*) [Finite T] :
    Nat.card (Coordinates p T) = Nat.card (LinearGroup p) * p.val ^ Nat.card T := by
  rw [Nat.card_prod]
  have he : Nat.card (Switches T p.val) = Nat.card (T → Fin p.val) :=
    Nat.card_congr Multiplicative.toAdd
  rw [he,Nat.card_fun,Nat.card_fin]

theorem degree_formula {Q : Type*} (p : Nat.Primes) (T d R : Type*) [Finite T] [Finite R]
    (bound : Nat.card Q ≤ Nat.card (Coordinates p T) *
      (Nat.card (Two → R) ^ Nat.card d * Nat.card R ^ (Nat.card d * Nat.card d))) :
    Nat.card Q ≤ Nat.card (LinearGroup p) * p.val ^ Nat.card T *
      Nat.card R ^ (2 * Nat.card d + Nat.card d ^ 2) := by
  rw [card_coordinates,Nat.card_fun,show Nat.card Two = 2 from Nat.card_fin _,
    ← pow_mul,← pow_add,← sq] at bound
  exact bound

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.head_lc
#print axioms ECPoints.Global.Prime.Excision.History.card_coordinates
#print axioms ECPoints.Global.Prime.Excision.History.degree_formula
