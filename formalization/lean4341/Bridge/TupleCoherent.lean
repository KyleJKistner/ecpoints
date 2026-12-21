import Bridge.TupleCoefficient

/-!
# Simultaneous finite coefficient primitives

Use the full character group of the actual archive quotient R_m.
The coefficient cup at a scalar s evaluates to the unscaled Weil
cup after multiplying the first input by s. All these evaluations
have a single primitive respecting the additive relations of R_m.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter Topology

set_option synthInstance.maxHeartbeats 180000
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Selmer.SwitchRing.Frame Arithmetic KummerPreimage Primitive
open Selmer.ResidualRows Selmer.Bar Selmer.ContinuousFibre Selmer.FibreSubgroup
open ECPoints.Curve ECPoints.Local.Unramified
open scoped Fin.NatCast ECPoints.Tate

open OAI.NumberTheory.Transcendence Modularity Arith Arith.LocalCoh
open ArithDual ArithDual.Audit
open scoped Fin.CommRing

open Module
namespace Twist.Higher
open TupleLevel
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes) (m : ℕ)
  (χ : Additive (GLoc q) →+ Fin p.val)
local notation "A" => localGeom E q
local notation "M" => Tuples p.val A
local notation "L" => level p.val A m
local notation "W" => source p.val A m
local notation "N" => period p.val m
local notation "jQ" => Rat.castHom (QL q)
local notation "eN" => symbol E N jQ
local notation "I" => Fin p.val
local notation "U" => localU E p q χ
local notation "G" => GLoc q
local notation "K" => Arith.Local.Qpbar q
local notation "J" => rho E p q m χ
local notation "b" => unscaled E p q m
variable {O : Type} [CommRing O] [StarRing O]
  (C : Cyclo.Data O (ZMod p.val) p.val)
local notation "S" => Cyclo.Data.R C m
local notation "σ" => Coeff.action C m A
local notation "Dμ" => S →+ Additive Kˣ

omit [E.IsElliptic] in
lemma scalar_act (s : S) (g : G) (x : L) : J g (σ s x) = σ s (J g x) := by
  obtain ⟨t,rfl⟩ := Coeff.surjective C m s
  apply Subtype.ext
  rw [rho_val,Coeff.apply_repr,Coeff.apply_repr,rho_val]
  exact Coeff.commute C A (U g) (commute _ _ g) t x.val

omit [E.IsElliptic] in
lemma scalar_kummer (s : S) {z : G → L} (hz : Kummer E p q m χ z) :
    Kummer E p q m χ ((σ s) ∘ z) := by
  let := tupleModule C p.property A
  obtain ⟨x,hx⟩ := hz
  obtain ⟨t,rfl⟩ := Coeff.surjective C m s
  refine ⟨t • x,fun g => ?_⟩
  rw [Function.comp_apply,Coeff.apply_repr,← hx,smul_sub]
  exact congrArg (· - t • x) (Coeff.commute C A (U g) (commute _ _ g) t x)

lemma scalar_balance (s : S) (x y : L) : b (σ s x) y = b x (σ (star s) y) :=
  Coeff.balance C m A b (shift_invariant eN (symbol_swap E N jQ) (divide_tuple E p q)) s x y

lemma equiv_b (g : G) (x y : L) :
    b (J g x) (J g y) = Characters.action p q g (b x y) := by
  obtain ⟨v,rfl⟩ := rotate_back (halfStep p.val m) y
  rw [power_rho]
  exact congrArg Additive.ofMul (equivariant E p q m χ g x v)

def characterPair (x y : L) : Dμ :=
  AddMonoidHom.mk' (fun s => b (σ s x) y) (fun s t => by
    rw [map_add]
    change b (σ s x + σ t x) y = _
    rw [map_add,AddMonoidHom.add_apply]
    rfl)

local notation "P" => characterPair E p q m C

lemma evaluate (x y : L) (s : S) : P x y s = b (σ s x) y := rfl

lemma at_one (x y : L) : P x y 1 = b x y := by
  rw [evaluate,map_one]; rfl

lemma left_add (x y z : L) : P (x+y) z = P x z + P y z := by
  apply AddMonoidHom.ext
  intro s
  rw [AddMonoidHom.add_apply]
  simp only [evaluate,map_add,AddMonoidHom.add_apply]
  rfl

lemma right_add (x y z : L) : P x (y+z) = P x y + P x z := by
  apply AddMonoidHom.ext
  intro s
  simp only [AddMonoidHom.add_apply,evaluate,map_add]
  rfl

lemma sesquilinear (x y : L) (s t u : S) :
    P (σ s x) (σ t y) u = P x y (u * (s * star t)) := by
  have h : star (star t) = t := star_star t
  rw [evaluate,evaluate,show u * (s * star t) = star t * (u * s) by ring,
    map_mul,map_mul,mul_apply,mul_apply,scalar_balance E p q m C (star t),h]

lemma character_act (g : G) (x y : L) (s : S) :
    P (J g x) (J g y) s = Characters.action p q g (P x y s) := by
  rw [evaluate,← scalar_act,equiv_b,evaluate]

def FullTest (z : G → L) : Prop :=
  ∀ w, Kummer E p q m χ w →
    ∃ c : G → (Dμ), IsLocallyConstant c ∧
      Characters.d1 p q c = fun g h => P (z g) (J g (w h))

variable (lc : LC₁ (𝓝) (fun g => χ (.ofMul g))) (hp : 3 ≤ p.val)

include lc in
theorem coherent_primitive {z w : G → L}
    (hz : Kummer E p q m χ z) (hw : Kummer E p q m χ w) :
    ∃ c : G → (Dμ), IsLocallyConstant c ∧
      Characters.d1 p q c = fun g h => P (z g) (J g (w h)) := by
  apply (Characters.coherent_iff p q _).mpr
  exact fun s => isotropic E p q m χ lc (scalar_kummer E p q m χ C s hz) w hw

include lc hp in
theorem full_annihilator (hm : m ≠ 0) (z : G → L) (hz : Regular E p q m χ z) :
    Kummer E p q m χ z ↔ FullTest E p q m χ C z := by
  refine ⟨fun h w hw => coherent_primitive E p q m χ C lc h hw,?_⟩
  intro ht
  apply (self_test E p q m χ lc hp hm z hz).mpr
  intro w hw
  have h1 := (Characters.coherent_iff p q _).mp (ht w hw) 1
  simp only [at_one] at h1
  exact h1

end Twist.Higher
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Twist.Higher.full_annihilator
