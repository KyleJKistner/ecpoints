import Bridge.CommonHistoryOutsideSubobject

/-!
# The quotient is equivariantly isomorphic with its uniformizer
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

/-- The uniformizer on N/T. -/
def quotientOmega : AddMonoid.End (Y₀) :=
  QuotientAddGroup.map Q.val Q.val (omega p E) (fun x hx => by
    change omega p E x ∈ Q.val
    rw [show omega p E x = 0 from Q.property.1 hx]
    exact Q.val.zero_mem)

/-- The Galois action on N/T. -/
def quotientAct (g : GQ) : AddMonoid.End (Y₀) :=
  QuotientAddGroup.map Q.val Q.val ((R₀) g) (fun x hx => Q.property.2 g x hx)

include hi

theorem compatible :
    ∃ e : (Y₀) ≃+ (P₀),
      (∀ z, e (quotientOmega p E Q z) = omega p E (e z)) ∧
      (∀ g z, e (quotientAct p E Q g z) = (R₀) g (e z)) := by
  obtain ⟨u,onto,ker,comm,act⟩ := quotient_map p E hi Q
  let e := (QuotientAddGroup.quotientAddEquivOfEq ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective u onto)
  refine ⟨e, ?_, ?_⟩
  · intro z
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective Q.val z
    exact comm x
  · intro g z
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective Q.val z
    exact act g x

#print axioms compatible

end ECPoints.Conductor.HaarFinite.Outside
