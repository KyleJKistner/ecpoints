import Bridge.ProcyclicSchemeAction
import Bridge.ProcyclicSchemeLimit
import Bridge.ProcyclicAbsoluteRotation

/-!
# The sign of the geometric rotation

The forward deck transformation induces multiplication by C.u.
Its inverse corresponds to star C.u. Both are computed on all
finite representatives before passing to the direct limit.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 220000

namespace ECPoints.Global.CyclotomicVariety.Model
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Global.NorthBridge.Signed
open ECPoints.PadicChart
open Selmer Selmer.Primitive Selmer.Bar Selmer.FibreSubgroup
open Selmer.SwitchRing.Frame.Arithmetic KummerPreimage
open Function Filter
open scoped Fin.CommRing Topology Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {α : Additive North.GQ →+ Fin p.val} (D : Model E p α)
local notation "A₀" => D.variety
local notation "T₀" => absolutePrimary E p
local notation "V₀" => absoluteTuples E p
variable {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
local notation "M₀" => absoluteModule E p C
local notation "H₀" => absoluteRep E p C α

local notation "F₀" => H1 (H₀) (𝓝)
local notation "S₀" => absoluteSelWith E p C α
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
    D.rotation x = Push.limit (A₀) (A₀) D.deck.hom ℚ p.val x := rfl

theorem rotation_ofLevel (x : S₁) :
    D.rotation ((A₀).ofLevel ℚ p.val n x) =
      (A₀).ofLevel ℚ p.val n (Push.level (A₀) (A₀) D.deck.hom ℚ _ x) :=
  Push.limit_ofLevel (A₀) (A₀) D.deck.hom ℚ p.val n x

theorem points_deck {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (j : North.QB →+* K) (x : (A₀).Point K) (i : Fin p.val) :
    (D.points j (Push.point (A₀) (A₀) D.deck.hom K x)).val i = (D.points j x).val (i+1) :=
  congrArg (coord E K) (D.image.embed_onPoints j x i)

theorem fromZn_deck (z : Z₁) :
    letI := M₀
    D.fromZn C n (Push.finiteCycle (A₀) (A₀) D.deck.hom ℚ _ z) = C.u • D.fromZn C n z := by
  let := M₀
  refine Subtype.ext (funext fun g => Subtype.ext (Subtype.ext (funext fun i => ?_)))
  change ((D.fromZn C n _).val g).val.val i = (C.u • (D.fromZn C n z).val g).val.val i
  rw [absolute_forward E p C,D.fromZn_points,D.fromZn_points]
  exact D.points_deck (RingHom.id North.QB) (z.val.val g) i


theorem fromHn_deck (x : H₁) :
    letI := M₀
    D.fromHn C n (Push.finiteClass (A₀) (A₀) D.deck.hom ℚ _ x) = C.u • D.fromHn C n x := by
  let := M₀
  obtain ⟨z,rfl⟩ := (A₀).mkHn_surjective ℚ _ x
  rw [Push.finiteClass_mk,D.fromHn_mk,D.fromHn_mk,D.fromZn_deck,map_smul]

variable (odd : 3 ≤ p.val)

theorem selmerEquiv_rotation (x : S∞) :
    letI := M₀
    D.selmerEquiv C odd (D.rotation x) = C.u • D.selmerEquiv C odd x := by
  let := M₀
  obtain ⟨i,z,rfl⟩ := (A₀).exists_ofLevel ℚ p.val x
  rw [D.rotation_ofLevel]
  apply Subtype.ext
  change (D.selmerEquiv C odd _).val = C.u • (D.selmerEquiv C odd _).val
  rw [D.selmerEquiv_ofLevel,D.selmerEquiv_ofLevel]
  exact D.fromHn_deck C i z.val

theorem selmerEquiv_inverse (x : S∞) :
    letI := M₀
    D.selmerEquiv C odd (D.rotation.symm x) = star C.u • D.selmerEquiv C odd x := by
  let := M₀
  have e := D.selmerEquiv_rotation C odd (D.rotation.symm x)
  rw [AddEquiv.apply_symm_apply] at e
  rw [e,← mul_smul,mul_comm,C.unitary,one_smul]

end ECPoints.Global.CyclotomicVariety.Model

#print axioms ECPoints.Global.CyclotomicVariety.Model.deck
#print axioms ECPoints.Global.CyclotomicVariety.Model.rotation_push
#print axioms ECPoints.Global.CyclotomicVariety.Model.rotation_ofLevel
#print axioms ECPoints.Global.CyclotomicVariety.Model.points_deck
#print axioms ECPoints.Global.CyclotomicVariety.Model.fromZn_deck
#print axioms ECPoints.Global.CyclotomicVariety.Model.selmerEquiv_rotation
#print axioms ECPoints.Global.CyclotomicVariety.Model.selmerEquiv_inverse
