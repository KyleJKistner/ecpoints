import Bridge.CommonHistoryOutsideSigned
import Bridge.ProcyclicPrimaryAction

/-!
# The uniformizer on the full geometric primary group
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

/-- Multiplication by the cyclotomic uniformizer on the p-primary
points of the zero-sum tuple model, before twisting. -/
def omega : AddMonoid.End (P₀) :=
  ((W₀).comp (P₀).subtype).codRestrict _ fun x => by
    obtain ⟨n,h⟩ := x.property
    exact ⟨n,(map_nsmul (W₀) (p.val ^ n) x.val).symm.trans
      ((congrArg (W₀) h).trans (map_zero _))⟩

omit [E.IsElliptic] in
theorem omega_val (x : P₀) : (omega p E x).val = (W₀) x.val := rfl

omit [E.IsElliptic] in
theorem omega_act (g : GQ) (x : P₀) :
    omega p E ((R₀) g x) = (R₀) g (omega p E x) := by
  apply Subtype.ext
  change rotate _ _ (absoluteTwist E p 0 g x.val) - absoluteTwist E p 0 g x.val =
    absoluteTwist E p 0 g (rotate _ _ x.val - x.val)
  rw [map_sub,absoluteTwist,Twist.commute]

omit [E.IsElliptic] in
theorem as_scalar (x : D₀) :
    let C := (ECPoints.Tate.model p).C
    letI := tupleModule C p.property (ECPoints.Tate.Geom E)
    (W₀) x = C.uniformInOrder • x := by
  let C := (ECPoints.Tate.model p).C
  let := tupleModule C p.property (ECPoints.Tate.Geom E)
  change rotate _ _ x - x = (C.rootInOrder - 1) • x
  rw [sub_smul,one_smul,tuple_root C p.property]

theorem omega_surjective : Surjective (omega p E) := by
  let C := (ECPoints.Tate.model p).C
  let := tupleModule C p.property (ECPoints.Tate.Geom E)
  let U := tupleModel C p.property (ECPoints.Tate.Geom E)
  have h := C.isogeny_surj p.property (Nat.card_zmod p.val) (U.divisible
    (ECPoints.Tate.divisible E p))
  intro x
  obtain ⟨y,hy⟩ := h x.val
  have e := (as_scalar p E y).trans hy
  obtain ⟨n,hn⟩ := (primary_iff p x.val).mp x.property
  have my : y ∈ P₀ := (primary_iff p y).mpr ⟨n+1,by
    rw [pow_succ]
    change ((W₀)^n) ((W₀) y) = 0
    rw [e,hn]⟩
  exact ⟨⟨y,my⟩,Subtype.ext e⟩

#print axioms omega_act
#print axioms omega_surjective

end ECPoints.Conductor.HaarFinite.Outside
