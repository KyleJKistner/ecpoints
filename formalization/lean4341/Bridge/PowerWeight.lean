import Bridge.PowerCup
import Bridge.PowerActual
import Bridge.ProcyclicColumnPair

/-!
# Localization of the ordinary Tate columns

The ordinary integral basis at p^m is multiplied by the primitive
weight to the m-th power. This identifies the actual geometric
frame at the two basis vectors with the H-lifts of the columns.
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

omit [E.IsElliptic] in
lemma local_embed (z : P) :
    (θ) (embed (h₀) z) = col (h₀) ((g₀) z) := by
  apply Subtype.ext
  funext i
  change (g₀) ((col (h₀) z).val i) = _
  rw [col_val,col_val,map_sub]
  simp [spike,apply_ite (g₀)]

include hp good in
lemma local_weight (z : T) :
    let := M
    (θ) (weight p.val (p.val^a) (C).rootInOrder • z) = F (h₀) ((θ) z) := by
  let := M
  refine (congrArg (θ) (weight_spec (C) (rot) z)).trans ?_
  have move (n : ℕ) :
      (θ) ((spin p.val (p.val^a) (nS) (P) ^ n) z) = (translate (B) 1 ^ n) ((θ) z) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ' (spin p.val (p.val^a) (nS) (P)),pow_succ' (translate («A» := L) (B) 1)]
      exact congrArg (translate (B) 1) ih
  simp only [F,weight,geom,end_neg,end_sum,map_neg,map_sum,move]

include hp good in
lemma local_weight_pow (m : ℕ) (z : T) :
    let := M
    (θ) (weight p.val (p.val^a) (C).rootInOrder ^ m • z) =
      (F (h₀) ^ m) ((θ) z) := by
  let := M
  dsimp only
  induction m with
  | zero => rw [pow_zero,pow_zero,one_smul]; rfl
  | succ m ih =>
    rw [pow_succ' (weight p.val (p.val^a) (C).rootInOrder),pow_succ' (F («A» := L) (h₀)),mul_smul,local_weight E p a hp good K q,ih]
    rfl

lemma local_single (m : ℕ) (i : Two) :
    let := M
    (W).t m (Pi.single i 1) = (F (h₀) ^ m) (col (h₀) (((x₀) m i).val)) := by
  let := M
  have hi : Pi.single i (1 : K.A) = (f) ∘ Pi.single i (1 : ℤ_[p]) := by
    funext t
    by_cases h : t = i <;> simp [h]
  change (θ) ((u) (Pi.single i 1) |>.val m) = _
  rw [hi,ordinary E p a hp good K χ lc,ordinary_value]
  exact (local_weight_pow E p a hp good K q m _).trans
    (congrArg _ (local_embed E p a q _))

lemma level_step (m : ℕ) (i : Two) :
    p.val • ((x₀) (m+1) i).val = ((x₀) m i).val := by
  let y := (D₀).basis (Pi.single i 1)
  change p.val • (g₀) ((D₀).tower.t (m+1) y) = (g₀) ((D₀).tower.t m y)
  rw [← map_nsmul,← (D₀).tower.step m y,(D₀).phi]

lemma up_col (m : ℕ) (i : Two) :
    up (h₀) m (col (h₀) ((x₀) (m+1) i)) = col (h₀) (((x₀) (m+1) i).val) := by
  apply Subtype.ext
  funext t
  rw [up_val,col_val,col_val]
  simp [spike]
  split_ifs <;> rfl

lemma local_lift (m : ℕ) (i : Two) :
    let := M
    up (h₀) m (H (h₀) m (col (h₀) ((x₀) (m+1) i))) = (W).t m (Pi.single i 1) := by
  let := M
  rw [up_H,up_col,H_val,← map_nsmul,← map_nsmul,level_step,
    local_single E p a hp good K χ lc q]

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.local_lift
