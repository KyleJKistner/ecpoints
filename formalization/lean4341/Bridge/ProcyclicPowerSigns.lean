import Bridge.ProcyclicPowerAction
import Bridge.ProcyclicPowerLimit
import Bridge.RelativeRotation

/-!
# Geometric rotation and relative tuple rotation

The order-N geometry induces the relative rotation by one, with
the inverse acting by minus one. Comparison starts on division
points, then passes through finite classes and the limit.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 7300
set_option synthInstance.maxHeartbeats 230000

namespace ECPoints.Global.RelativeVariety.Model
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.RelativeTwist
open ECPoints.PadicChart
open Selmer Selmer.Primitive Selmer.Bar Selmer.FibreSubgroup KummerPreimage
open Function Filter
open scoped Fin.CommRing Topology Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {a : ℕ}
  {α : Additive North.GQ →+ Fin (p.val ^ (a+1))} (D : Model E p a α)
local notation "N₀" => p.val ^ (a+1)
local notation "B₀" => RelativeTwist.kernel (pow_succ p.val a)
local notation "A₀" => D.variety
local notation "T₀" => RelativeTwist.torsion (B₀) E p
local notation "V₀" => RelativeTwist.Tuples (B₀) (Tate.Geom E)
local notation "H₀" => RelativeTwist.rep (B₀) E p α
local notation "F₀" => H1 (H₀) (𝓝)
local notation "S₀" => RelativeTwist.sel (B₀) E p α
variable (n : ℕ)
local notation "Z₁" => SAV.AbVar.Zn (A₀) ℚ (p.val ^ n)
local notation "H₁" => SAV.AbVar.Hn (A₀) ℚ (p.val ^ n)
local notation "S₁" => SAV.AbVar.Sel (A₀) ℚ (p.val ^ n)

open CategoryTheory
open scoped MonObj
local notation "S∞" => SAV.AbVar.SelInf (A₀) ℚ p.val

def deck : (A₀).sch ≅ (A₀).sch := D.image.deckIso

instance deck_hom : IsMonHom D.deck.hom := D.image.deck_hom
instance deck_inv : IsMonHom D.deck.inv := D.image.deck_inv

def rotation : (S∞) ≃+ (S∞) := D.image.selRotation ℚ p.val

theorem rotation_push (x : S∞) :
    D.rotation x = CyclotomicVariety.Push.limit (A₀) (A₀) D.deck.hom ℚ p.val x := rfl

theorem rotation_ofLevel (x : S₁) :
    D.rotation ((A₀).ofLevel ℚ p.val n x) =
      (A₀).ofLevel ℚ p.val n (CyclotomicVariety.Push.level (A₀) (A₀) D.deck.hom ℚ _ x) :=
  CyclotomicVariety.Push.limit_ofLevel (A₀) (A₀) D.deck.hom ℚ p.val n x

theorem points_deck {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (j : North.QB →+* K) (x : (A₀).Point K) (i : Fin (N₀)) :
    (D.points j (CyclotomicVariety.Push.point (A₀) (A₀) D.deck.hom K x)).val i = (D.points j x).val (i+1) :=
  congrArg (CyclotomicVariety.coord E K) (D.image.embed_onPoints j x i)


theorem fromZn_deck (z : Z₁) :
    D.fromZn n (CyclotomicVariety.Push.finiteCycle (A₀) (A₀) D.deck.hom ℚ _ z) =
      RelativeTwist.rotateZ (B₀) E p α 1 (D.fromZn n z) := by
  refine Subtype.ext (funext fun g => Subtype.ext ?_)
  rw [RelativeTwist.rotateZ_apply,D.fromZn_points,D.fromZn_points]
  exact Subtype.ext (funext fun i => D.points_deck (RingHom.id North.QB) (z.val.val g) i)

theorem fromHn_deck (x : H₁) :
    D.fromHn n (CyclotomicVariety.Push.finiteClass (A₀) (A₀) D.deck.hom ℚ _ x) =
      RelativeTwist.rotateH (B₀) E p α 1 (D.fromHn n x) := by
  obtain ⟨z,rfl⟩ := (A₀).mkHn_surjective ℚ _ x
  rw [CyclotomicVariety.Push.finiteClass_mk,D.fromHn_mk,D.fromHn_mk,D.fromZn_deck,
    RelativeTwist.rotateH_mk]

variable (odd : 3 ≤ p.val)

theorem selmerEquiv_rotation (x : S∞) :
    D.selmerEquiv odd (D.rotation x) = RelativeTwist.rotation (B₀) E p α 1 (D.selmerEquiv odd x) := by
  obtain ⟨i,z,rfl⟩ := (A₀).exists_ofLevel ℚ p.val x
  refine (congrArg (D.selmerEquiv odd) (D.rotation_ofLevel i z)).trans ?_
  let w := CyclotomicVariety.Push.level (A₀) (A₀) D.deck.hom ℚ (p.val ^ i) z
  have h := D.selmerEquiv_ofLevel i odd w
  have k := D.selmerEquiv_ofLevel i odd z
  apply Subtype.ext
  exact (h.trans (D.fromHn_deck i z.val)).trans
    ((congrArg (RelativeTwist.rotateH (B₀) E p α 1) k.symm).trans
      (RelativeTwist.rotation_val (B₀) E p α 1 _).symm)

theorem selmerEquiv_inverse (x : S∞) :
    D.selmerEquiv odd (D.rotation.symm x) =
      RelativeTwist.rotation (B₀) E p α (-1) (D.selmerEquiv odd x) := by
  have e := D.selmerEquiv_rotation odd (D.rotation.symm x)
  rw [AddEquiv.apply_symm_apply] at e
  let z := D.selmerEquiv odd (D.rotation.symm x)
  exact (RelativeTwist.rotation_zero (B₀) E p α z).symm.trans
    ((congrArg (fun d => RelativeTwist.rotation (B₀) E p α d z)
      (neg_add_cancel (1 : Fin (N₀))).symm).trans
      ((RelativeTwist.rotation_add (B₀) E p α (-1) 1 z).trans
        (congrArg (RelativeTwist.rotation (B₀) E p α (-1)) e.symm)))

end ECPoints.Global.RelativeVariety.Model

#print axioms ECPoints.Global.RelativeVariety.Model.rotation_push
#print axioms ECPoints.Global.RelativeVariety.Model.rotation_ofLevel
#print axioms ECPoints.Global.RelativeVariety.Model.points_deck
#print axioms ECPoints.Global.RelativeVariety.Model.fromZn_deck
#print axioms ECPoints.Global.RelativeVariety.Model.selmerEquiv_rotation
#print axioms ECPoints.Global.RelativeVariety.Model.selmerEquiv_inverse
