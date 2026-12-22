import Bridge.CommonHistoryOutsidePrimary

/-!
# The exponent and the ramification of the signed character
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

/-- The identification of the abstract marked generator with a tuple
index. Exponents of the twist have a minus sign in the chosen basis. -/
def letter : (C₀) ≃* Multiplicative (Fin p.val) :=
  (firstMap p).trans ((coord p 0).symm.toAddEquiv.trans (collapse p)).toMultiplicative

theorem sign_eval (g : GQ) :
    sign p f (.ofMul g) = (letter p (f g)).toAdd := rfl

theorem sign_zero (g : GQ) : sign p f (.ofMul g) = 0 ↔ f g = 1 := by
  rw [sign_eval]
  change letter p (f g) = 1 ↔ _
  exact map_eq_one_iff _ (letter p).injective

theorem sign_ramification (hf : IsLocallyConstant f) (q : Nat.Primes) :
    q ∈ primes p T f hf ↔ q ∉ ({p} ∪ T : PrimeSet) ∧
      ∃ i ∈ inertia q, sign p f (.ofMul (loc q i)) ≠ 0 := by
  have cyc : IsPGroup p.val (C₀) :=
    IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card,ZMod.card])
  simp only [mem_primes p T cyc f hf q,ne_eq,sign_zero]

omit [E.IsElliptic] in
theorem signed_action (g : GQ) (z : P₀) :
    (absoluteAction E p (sign p f) g z).val =
      (rotate p.val (ECPoints.Tate.Geom E) ^ (-(letter p (f g)).toAdd).val) ((R₀) g z).val := by
  apply Subtype.ext
  funext i
  rw [rotate_pow_apply,Fin.cast_val_eq_self]
  change ECPoints.Tate.act E g (z.val.val (i - sign p f (.ofMul g))) =
    ECPoints.Tate.act E g (z.val.val ((i + -(letter p (f g)).toAdd) - 0))
  rw [sign_eval,sub_zero,sub_eq_add_neg]

#print axioms sign_ramification
#print axioms signed_action

end ECPoints.Conductor.HaarFinite.Outside
