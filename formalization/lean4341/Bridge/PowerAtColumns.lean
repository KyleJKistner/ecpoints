import Bridge.PowerWeight
import Bridge.PowerValues

/-!
# The finite primitive columns in the arithmetic chart

The actual chart gives values in the finite division groups and has
the prescribed ordinary H-lifts at every level. The final power of π
recovers the corresponding ordinary level-one column.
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

lemma tower_phi :
    letI := M
    (W).φ = pi (h₀) := by
  let := M
  exact AddMonoidHom.ext (chart_phi E p a hp good K χ lc q)

lemma tower_compatible :
    letI := M
    (W).Compatible := by
  let := M
  exact Tower.Place.compatible ((D).frameAt_compatible (u) (A) (act₀)) (p₀)

def liftedColumns (m : ℕ) : Columns (h₀) (L) m (C) :=
  letI := M
  ofTower (h₀) m (C) (W) (tower_phi E p a hp good K χ lc q)
    (tower_compatible E p a hp good K χ lc q)
    ((D).O.digits) (PowerLocal.divisible E p q a)
    ((x₀) (m+1)) (local_lift E p a hp good K χ lc q m)

local notation "Y" => liftedColumns E p a hp good K χ lc q

theorem lifted_values (m : ℕ) (x : Two → K.A) :
    letI := M
    up (h₀) m (((Y) m).τ x) = (W).t m x := by
  let := M
  exact up_values (h₀) m (C) (W) (tower_phi E p a hp good K χ lc q) x

theorem first_column (i : Two) :
    letI := M
    ((W).t 1 (Pi.single i 1)).val 0 = ((x₀) 1 i).val := by
  let := M
  have hi : (C).ρ ∘ Pi.single i (1 : K.A) = Pi.single i 1 := by
    funext t
    by_cases h : t = i <;> simp [h]
  change ((X).i ((D).tower.t 1 ((u) (Pi.single i 1)))).val 0 =
    (g₀) ((D₀).tower.t 1 ((D₀).basis (Pi.single i 1)))
  rw [chart_first E p a hp good K χ lc,hi,(D₀).first_basis]
  rfl

theorem value_first (m : ℕ) (i : Two) :
    ((((Y) (m+1)).τ ((C).π ^ m • Pi.single i 1)).val 0).val =
      ((x₀) 1 i).val := by
  let := M
  have step : (W).t (m+1) ((C).π ^ m • Pi.single i 1) = (W).t 1 (Pi.single i 1) := by
    rw [Nat.add_comm m 1]
    exact Tower.raise_index (tower_compatible E p a hp good K χ lc q) 1 m _
  refine (congrArg (fun z : V => z.val 0)
    ((lifted_values E p a hp good K χ lc q (m+1) _).trans step)).trans ?_
  exact first_column E p a hp good K χ lc q i

end ECPoints.Global.NorthBridge.Higher

#print axioms ECPoints.Global.NorthBridge.Higher.liftedColumns
#print axioms ECPoints.Global.NorthBridge.Higher.value_first
