import Bridge.CommonHistoryOutsidePrimary

/-!
# The geometric kernel is the actual residual representation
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


def diagonal : (V₀) →+ P₀ :=
  AddMonoidHom.mk' (fun v =>
    ⟨⟨fun _ => (ECPoints.Tate.grid E p).residue v, by
      change ∑ _ : Fin p.val, (ECPoints.Tate.grid E p).residue v = 0
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        (ECPoints.Tate.grid E p).residue_kill]⟩,
      (primary_iff p _).mpr ⟨1,by
        rw [pow_one]
        exact sub_self _⟩⟩)
    (fun x y => Subtype.ext (Subtype.ext (funext fun _ => map_add _ x y)))

local notation "δ₀" => diagonal p E

theorem diagonal_val (v : V₀) (i : Fin p.val) :
    ((δ₀) v).val.val i = (ECPoints.Tate.grid E p).residue v := rfl

theorem diagonal_inj : Injective (δ₀) :=
  fun _ _ h => (ECPoints.Tate.grid E p).residue_injective
    (congrArg (fun x : P₀ => x.val.val 0) h)

theorem diagonal_act (g : GQ) (v : V₀) :
    (R₀) g ((δ₀) v) = (δ₀) (residual E p g v) :=
  Subtype.ext (Subtype.ext (funext fun _ => ECPoints.Tate.residual_action E p g v))

theorem diagonal_kill (v : V₀) : omega p E ((δ₀) v) = 0 := Subtype.ext (sub_self _)

theorem diagonal_full (x : P₀) (hx : omega p E x = 0) : ∃ v, (δ₀) v = x := by
  let C := (ECPoints.Tate.model p).C
  let s := Nat.card_zmod p.val
  let := tupleModule C p.property (ECPoints.Tate.Geom E)
  let U := tupleModel C p.property (ECPoints.Tate.Geom E)
  have h : x.val ∈ ((C.integralOrder p.property s).isogeny (D₀)).ker :=
    AddMonoidHom.mem_ker.mpr ((as_scalar p E x.val).symm.trans (congrArg Subtype.val hx))
  have hz : p.val • x.val.val 0 = 0 :=
    AddMonoidHom.mem_ker.mp (U.evaluate p.property s ⟨x.val,h⟩).property
  obtain ⟨v,hv⟩ := (ECPoints.Tate.grid E p).residue_full _ hz
  exact ⟨v, Subtype.ext (Subtype.ext
    (funext fun i => hv.trans ((U.fixed_iff p.property s x.val).mp h i).symm))⟩

def residueEquiv : (V₀) ≃+ (omega p E).ker :=
  AddEquiv.ofBijective ((δ₀).codRestrict _ (fun v => diagonal_kill p E v))
    ⟨fun _ _ h => diagonal_inj p E (congrArg Subtype.val h), fun y => by
      obtain ⟨v,h⟩ := diagonal_full p E y.val y.property
      exact ⟨v,Subtype.ext h⟩⟩

theorem card_residue : Nat.card (omega p E).ker = p.val^2 := by
  rw [← Nat.card_congr (residueEquiv p E).toEquiv]
  change Nat.card (Fin 2 → ZMod p.val) = _
  simp [Nat.card_eq_fintype_card,ZMod.card]

#print axioms diagonal_full
#print axioms diagonal_act
#print axioms card_residue

end ECPoints.Conductor.HaarFinite.Outside
