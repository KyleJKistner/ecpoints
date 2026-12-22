import Bridge.CommonHistoryOutsideQuotient

/-!
# Local fixed spaces on the original module and the quotient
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

variable (q : Nat.Primes)

/-- H⁰(G_q, N[ω]) before twisting. -/
def localFixed : Set (P₀) :=
  {x | omega p E x = 0 ∧ ∀ g : GLoc q, (R₀) (loc q g) x = x}

/-- H⁰(G_q, (N/T)[ω]), the kernel taken *after* quotienting. -/
def quotientFixed : Set (Y₀) :=
  {x | quotientOmega p E Q x = 0 ∧ ∀ g : GLoc q, quotientAct p E Q (loc q g) x = x}

theorem local_card_pos : 0 < Nat.card (localFixed p E q) := by
  have fk : Finite (omega p E).ker := Nat.finite_of_card_ne_zero
    ((card_residue p E).symm ▸ pow_ne_zero 2 p.property.ne_zero)
  have fi : Finite ↥(localFixed p E q) := Finite.of_injective
    (fun x : ↥(localFixed p E q) => (⟨x.val,x.property.1⟩ : (omega p E).ker))
    (fun _ _ h => Subtype.ext (congrArg (fun y : (omega p E).ker => y.val) h))
  let : Nonempty ↥(localFixed p E q) := ⟨⟨0,map_zero _,fun g => map_zero _⟩⟩
  exact Nat.card_pos

include hi

theorem fixed_card :
    Nat.card (quotientFixed p E Q q) = Nat.card (localFixed p E q) := by
  obtain ⟨e,he,act⟩ := compatible p E hi Q
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv ?_)
  intro x
  have z : quotientOmega p E Q x = 0 ↔ omega p E (e x) = 0 :=
    ⟨fun h => (he x).symm.trans ((congrArg e h).trans (map_zero e)),
      fun h => e.injective ((he x).trans (h.trans (map_zero e).symm))⟩
  refine and_congr z (forall_congr' fun g => ?_)
  exact ⟨fun h => (act (loc q g) x).symm.trans (congrArg e h),
    fun h => e.injective ((act (loc q g) x).trans h)⟩

#print axioms local_card_pos
#print axioms fixed_card

end ECPoints.Conductor.HaarFinite.Outside
