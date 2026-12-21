import Bridge.FiniteChart
import Bridge.TupleFrameKummer

/-!
# Exact finite cup products for a prescribed signed frame

Equivariance of the finite representation is forced by the local tower
square. The cochain primitive comes from the finite geometric Kummer
condition at that precision. No extra normalization of the two columns
is required.
-/
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 140000
namespace ECPoints.Global.FiniteChart
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL North
open Selmer Primitive Bar KummerPreimage SwitchRing.Frame Arithmetic
open ECPoints.PadicChart Twist Twist.Higher
open Function Topology

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p q : Nat.Primes}
  {J : Type} [CommRing J] [StarRing J] {C : Cyclo.Data J (ZMod p) p.val}
  {m : ℕ} (F : WeilFrame E p q m C) (χ : Additive (GLoc q) →+ Fin p.val)
  {L : GLoc q →* Module.End J (Two → J)}
  (W : Tower C.π L (𝓝) (localU E p q χ))
  (cmp : ∀ t, W.t m t = (F.i (C.fJ m ∘ t)).val)

local notation "d" => twistMultiplier p q m C
local notation "R" => F.rep χ
local notation "φ" => C.fJ m


include cmp in
theorem at_action (g : GLoc q) (x : Two → J) :
    (φ) ∘ L g x = (R) g ((φ) ∘ x) := by
  apply F.i.injective
  rw [F.rep_apply]
  apply Subtype.ext
  rw [← cmp,W.act,cmp]
  rfl

include cmp in
theorem at_kummer {x : GLoc q → Two → J} (hx : Principal (localU E p q χ) (W.t m ∘ x)) :
    Kummer E p q m χ (F.i ∘ fun g => (φ) ∘ x g) := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨a,fun g => (congrFun ha g).trans (cmp _)⟩

theorem at_pair (C : Cyclo.Data J (ZMod p) p.val) (m : ℕ) (x y : Two → J) :
    (form (C.R m)).pair (C.fJ m ∘ x) (C.fJ m ∘ y) = C.fJ m ((form J).pair x y) := by
  simp only [form,Function.comp_apply,map_sub,map_mul,C.starf]


include cmp in
theorem at_level (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (ψ : GLoc q →* J)
    (char : ∀ g, (φ) (ψ g) = (d) g) : At W (form J) ψ m (φ) := by
  intro x y hx hy
  let z := fun g => (φ) ∘ x.val g
  let w := fun g => (φ) ∘ y.val g
  obtain ⟨a,ha,he⟩ := (F.cup_transfer χ z w).mp
    (coherent_primitive E p q m χ C lc
      (at_kummer F χ W cmp hx) (at_kummer F χ W cmp hy))
  refine ⟨a,(IsLocallyConstant.iff_eventually_eq _).mp ha,?_⟩
  intro g h
  rw [char]
  refine (congrFun (congrFun he g) h).trans ?_
  change (form (C.R m)).pair ((φ) ∘ x.val g) ((R) g ((φ) ∘ y.val h)) = _
  rw [← at_action F χ W cmp,at_pair]
  rfl

end ECPoints.Global.FiniteChart

#print axioms ECPoints.Global.FiniteChart.at_action
#print axioms ECPoints.Global.FiniteChart.at_kummer
#print axioms ECPoints.Global.FiniteChart.at_level
