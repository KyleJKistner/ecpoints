import Bridge.PowerAtColumns
import Bridge.TupleLower

/-!
# Nonzero on the last ideal

Reduction of the finite pairing at the last power of π is the
ordinary order-p Weil pairing of the two localized Tate columns.
This proves perfectness at all positive precisions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 175000
namespace ECPoints.Global.NorthBridge.Higher

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame
open Selmer.SwitchRing.Frame.Arithmetic (TateData baseline)
open Function Topology ECPoints.PrimePowerSwitch

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (a : ℕ) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  (K : Coef.Model p.val (p.val ^ (a+1)))
  (χ : Additive (GKS (supQ s)) →+ Fin (p.val ^ (a+1)))
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "R" => GKS (supQ s)
local notation "nS" => p.val^(a+1)
local notation "N₀" => (rfl : p.val^(a+1) = p.val^(a+1))
local notation "C" => K.C
local notation "T" => Core p.val (p.val^a) (nS) (P)
local notation "M" => tupleOrder (C) (D₀) (N₀) K.primitive (P)
local notation "rot" => tupleOrder_spec (C) (D₀) (N₀) K.primitive
local notation "plain₀" => plain (C) (D₀) (N₀) K.primitive K.complete (rot)
local notation "f" => coefficient (D₀) (C) K.complete

local notation "D" => data E p a hp good K χ lc
local notation "A" => matrix E p a hp good K χ
local notation "d" => multiplier E p a hp good K
local notation "u" => frame E p a hp good K χ lc
local notation "act₀" => act E p a hp good K χ lc

open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ECPoints.RelativeTwist (kernel Tuples translate toTuple primitiveEquiv)
open ECPoints.PadicChart
open scoped Fin.CommRing Classical ECPoints.Tate

variable (q : Nat.Primes)
local notation "j" => Prime.loc point s q
local notation "B" => kernel (pow_succ p.val a)
local notation "L" => Curve.localGeom E q
local notation "V" => Tuples (B) (L)
local notation "Φ" => primitiveEquiv (pow_succ p.val a) (L)
local notation "I" => Iff.mpr (Nat.irreducible_iff_nat_prime p.val) p.property

local notation "ξ" => localChar p a χ q
local notation "U" => RelativeTwist.action (B) (Curve.localAction E q) (ξ)
local notation "M₁" => localModule E p a K q
local notation "X" => chart E p a hp good K χ lc q

open PrimitivePair
local notation "h₀" => pow_succ p.val a
local notation "p₀" => PowerLocal.Chart.place (X) (D) (u) (A) (act₀)
local notation "W" => Tower.Place.localTower (p₀)
local notation "θ" => localization E p a q s
local notation "g₀" => Signed.localPoint E q s
local notation "x₀" => Signed.localColumn E p hp good q

local notation "Y" => liftedColumns E p a hp good K χ lc q

open OAI.NumberTheory.Transcendence.Modularity
open ECPoints.PadicChart.TupleLevel (symbol tor lower_symbol)
local notation "jQ" => Rat.castHom (North.QL q)
local notation "e₀" => fun m => symbol E (p.val^(m+1)) (jQ)

lemma level_first (m : ℕ) (i : Two) :
    ((x₀) 1 i).val = p.val ^ m • ((x₀) (m+1) i).val := by
  induction m with
  | zero => rw [pow_zero,one_smul]
  | succ m ih =>
    rw [pow_succ p.val m,mul_smul,level_step E p hp good q]
    exact ih

theorem socle_read (m : ℕ) :
    ((Y) (m+1)).char ((e₀) (m+1)) (star (((C).fJ (m+1) (C).π)^m)) =
      symbol E (p.val^1) (jQ) ((x₀) 1 0) ((x₀) 1 1) := by
  rw [← map_pow,← (C).starf,Columns.char_apply,star_star]
  let y := (((Y) (m+1)).τ ((C).π ^ m • Pi.single 1 1)).val 0
  have h₁ : y.val = ((x₀) 1 1).val := value_first E p a hp good K χ lc q m 1
  have h₂ : y = p.val ^ (m+1) • (x₀) (m+1+1) 1 :=
    Subtype.ext (h₁.trans (level_first E p hp good q (m+1) 1))
  change symbol E (p.val^(m+1+1)) (jQ) ((x₀) (m+1+1) 0) y = _
  rw [h₂]
  exact lower_symbol E (jQ)
    (show p.val^(m+1+1) = p.val^(m+1)*(p.val^1) from pow_add _ _ _)
    _ _ _ _ (level_first E p hp good q (m+1) 0) (level_first E p hp good q (m+1) 1)

theorem perfect (m : ℕ) (hm : 0 < m) :
    Bijective (TupleLevel.Coeff.translate (((Y) m).char ((e₀) m))) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  refine PrimitivePair.perfect (C) n _ ?_
  rw [socle_read]
  exact fun he => (Signed.column_pair_all E p hp good q 1).ne_one
    (by rw [pow_one]; exact p.property.one_lt) (congrArg Additive.toMul he)

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.socle_read
#print axioms ECPoints.Global.NorthBridge.Higher.perfect
