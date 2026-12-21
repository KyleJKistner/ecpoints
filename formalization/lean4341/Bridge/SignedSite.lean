import Bridge.FiniteComputed
import Bridge.SignedOrthogonal
import Bridge.ProcyclicColumnMap
import Bridge.ProcyclicPositive

/-!
# The actual signed Kummer site at a fixed prime

The determinant on the global signed columns and the multiplier
in the finite local character pairing agree at every precision.
Hence the fixed-prime site needs no additional Weil data.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 180000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.PadicChart Twist.Higher
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology Boundary ContinuousFibre Normalize

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (complete : Complete C.π) (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "D" => data E p hp good C complete χ lc
local notation "u" => frame E p hp good C complete χ lc
local notation "A₀" => matrix E p hp good C complete χ
local notation "ρ₀" => act E p hp good C complete χ lc
local notation "d₀" => multiplier E p hp good C complete
local notation "X₀" => chart E p hp good C complete χ lc


variable (q : Nat.Primes) (m : ℕ)
local notation "j" => Prime.loc NorthBridge.point s q
local notation "x₀" => localColumn E p hp good q m

theorem local_det (g : North.GLoc q) :
    C.fJ m ((d₀) ((j) g)) = twistMultiplier p q m C g := by
  have b : m ≤ (p.val-1)*m := Nat.le_mul_of_pos_left m (Nat.sub_pos_of_lt p.property.one_lt)
  rw [← det E p hp good C complete b,← loc_square,power_π,multiplier_val]
  have h : PadicInt.toZModPow m (Tate.character p (North.loc q g)) = omega p q m g := by
    change PadicInt.toZModPow m (North.cycl p (North.loc q g)).val = _
    rw [Curve.local_cycl_at]
    rfl
  rw [h,← map_natCast (coeff C (D₀).prime b),ZMod.natCast_zmod_val]


/-- This statement only requires the local tower at the tested prime. -/
theorem at_signed (hm : 0 < m) :
    letI := tupleModule C (D₀).prime (P)
    FiniteChart.At (((X₀) q).place (D) (u) (A₀) (ρ₀)).localTower
      (form J) ((d₀).comp (j)) m (C.fJ m) := by
  let := tupleModule C (D₀).prime (P)
  let F := weilFrameOf E p q m C hm.ne' ((x₀) 0) ((x₀) 1)
    (column_pair E p hp good q m hm.ne')
  exact FiniteChart.at_level F (localChar p χ q) (((X₀) q).place (D) (u) (A₀) (ρ₀)).localTower
    (frame_map E p hp good C complete χ lc q m) (localChar_lc p χ lc q)
    ((d₀).comp (j)) (local_det E p hp good C complete q m)

variable (M : Prime.Marks s)
local notation "B₀" => Prime.sites NorthBridge.point M

/-- The site needed by the simultaneous switch family, with the exact
rank parameter at the coefficient prime and at every other prime. -/
def computedSite [StarRing (ZMod p)] [TrivialStar (ZMod p)] {m : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι] (hm : 0 < m)
    (ν₀ : GKS (supQ s) →* Switches ι p.val)
    (Q : FixedDiagram (B₀) (𝓝) (fun _ => 𝓝) (reduce (A₀) (C.fJ m)) ν₀)
    (G : Diagram (B₀) (Frame.action (A₀) C.ρ) (𝓝) (fun _ => 𝓝))
    (v : s) (fixed : ∀ g, ν₀ ((B₀).loc v g) = 1)
    (base : Q.base.pos v = chartBase E p hp good C complete χ lc M m ν₀ v)
    (res : G.pos v = chartResidual E p hp good C complete χ lc M v) :
    letI := tupleModule C (D₀).prime (P)
    ComputedSite C hm (A₀) ν₀ (d₀) Q G (D) (u) (ρ₀) v
      (if v.val.val = p.val then 1 else 0) := by
  letI := tupleModule C (D₀).prime (P)
  exact FiniteChart.site C hm (A₀) ν₀ (d₀) Q G (D) (u) (ρ₀) v ((X₀) v.val) fixed
    (at_signed E p hp good C complete χ lc v.val m hm) base res

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.local_det
#print axioms ECPoints.Global.NorthBridge.Signed.at_signed
#print axioms ECPoints.Global.NorthBridge.Signed.computedSite
