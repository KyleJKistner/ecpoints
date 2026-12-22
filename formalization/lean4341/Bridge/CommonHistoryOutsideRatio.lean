import Bridge.CommonHistoryOutsideFixed

/-!
# Tamagawa ratio one for every residual submodule
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7900

namespace ECPoints.Conductor.HaarFinite.Outside
open ECPoints.Statement ECPoints.PowerLocal Tame
open OAI.NumberTheory.RankCircuits.XL North
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}
  (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

open ECPoints.CyclicRank ECPoints.Curve
open ECPoints.Global.NorthBridge ECPoints.Global.NorthBridge.Signed
open ECPoints.Global.RelativeVariety.Residues ECPoints.RelativeTwist.Prime
open Selmer.Primitive
open scoped ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (hi : (residual E p).IsIrreducible)
local notation "C₀" => Multiplicative (ZMod p.val)
local notation "λ₀" => MulEquiv.toMonoidHom (firstMap p)
variable (f : GQ →* Multiplicative (ZMod p.val))

open Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL Gal Reef
local notation "D₀" => absoluteTuples E p
local notation "P₀" => absolutePrimary E p
local notation "W₀" => TupleLevel.pi p.val (ECPoints.Tate.Geom E)
local notation "R₀" => absoluteAction E p 0
local notation "V₀" => Leaf p

local notation "δ₀" => diagonal p E

variable (Q : subobjects p E)
local notation "Y₀" => (absolutePrimary E p) ⧸ (Subtype.val Q)

/-- Smith II Definition 2.4 with S the ramification set outside V₀. -/
def tamagawa (S : PrimeSet) : ℝ :=
  ∏ q ∈ S, (Nat.card (quotientFixed p E Q q) : ℝ) / (Nat.card (localFixed p E q) : ℝ)

def worst (S : PrimeSet) : ℝ := ⨆ Q : subobjects p E, tamagawa p E Q S

def normalized (χ : ↥(sample p T (C₀) X)) : ℝ :=
  (fixedSize p E χ.val : ℝ) / worst p E (primes p T χ.val (lc p T χ))

include hi

theorem tamagawa_one (S : PrimeSet) : tamagawa p E Q S = 1 := by
  refine Finset.prod_eq_one fun q _ => ?_
  rw [fixed_card p E hi Q q]
  exact div_self (Nat.cast_ne_zero.mpr (local_card_pos p E q).ne')

theorem worst_one (S : PrimeSet) : worst p E S = 1 := by
  let := subobjects_nonempty p E
  simp only [worst,tamagawa_one p E hi,ciSup_const]

theorem normalized_eq (χ : ↥(sample p T (C₀) X)) :
    normalized p T E χ = (fixedSize p E χ.val : ℝ) := by
  rw [normalized,worst_one p E hi,div_one]

#print axioms worst_one
#print axioms normalized_eq

end ECPoints.Conductor.HaarFinite.Outside
