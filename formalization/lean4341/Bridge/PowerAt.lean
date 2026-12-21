import Bridge.PowerAtPerfect
import Bridge.PowerSites

/-!
# Actual local Kummer orthogonality at every positive precision

The multiplier is the local p-adic cyclotomic character in the
finite quotient. The columns and the coefficient action both come
from the common integral frame.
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

open ECPoints.PadicChart.Twist.Higher (omega)
lemma local_det (m : ℕ) (g : North.GLoc q) :
    (C).fJ m ((d) ((j) g)) = ↑(omega p q m g).val := by
  have bound : m ≤ (nS).totient*m :=
    Nat.le_mul_of_pos_left m (Nat.totient_pos.mpr (pow_pos p.property.pos _))
  rw [← det E p a hp good K bound,← loc_square,power_π]
  have h : PadicInt.toZModPow m (Tate.character p (North.loc q g)) = omega p q m g := by
    change PadicInt.toZModPow m (North.cycl p (North.loc q g)).val = _
    rw [Curve.local_cycl_at]
    rfl
  rw [h,← map_natCast (traceScalar (C) (D₀).prime (N₀) K.primitive bound),
    ZMod.natCast_zmod_val]

theorem pair_at (m : ℕ) (hm : 0 < m) :
    PairAt E p a hp good K χ lc m q := by
  let := M
  exact PrimitivePair.at_level E p q a m (ξ) ((Y) m) (W)
    (lifted_values E p a hp good K χ lc q m) (localChar_lc p a χ lc q)
    ((d).comp (j)) (local_det E p a hp good K q m)
    (perfect E p a hp good K χ lc q m hm)

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.local_det
#print axioms ECPoints.Global.NorthBridge.Higher.pair_at
