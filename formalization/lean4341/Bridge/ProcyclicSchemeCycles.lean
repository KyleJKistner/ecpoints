import Bridge.ProcyclicSchemeEquiv
import Bridge.ProcyclicAbsoluteTorsion

/-!
# Uniform finite levels of continuous primary cocycles

A finite level of the SAV model is sent to the actual signed cocycles,
before taking cohomology. Every signed cocycle occurs at some level.
Its class vanishes precisely when the original finite-level cocycle
has a primitive killed by a possibly larger power of p.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000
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

local notation "P₀" => SAV.AbVar.Point (A₀) (AlgebraicClosure ℚ)

def inclusion : T₀ →+ P₀ := D.globalPoints.symm.toAddMonoidHom.comp (T₀).subtype

lemma inclusion_at (x : T₀) : D.globalPoints (D.inclusion x) = x.val :=
  D.globalPoints.apply_symm_apply x.val

lemma inclusion_injective : Injective D.inclusion :=
  D.globalPoints.symm.injective.comp Subtype.val_injective

theorem inclusion_bound (x : T₀) :
    ∃ n : ℕ, (p.val ^ n : ℕ) • D.inclusion x = 0 := by
  obtain ⟨n,hn⟩ := x.property
  refine ⟨n,?_⟩
  apply D.globalPoints.injective
  rw [map_nsmul,inclusion_at,map_zero]
  exact hn

theorem inclusion_of_bound {n : ℕ} {x : P₀} (hx : (p.val ^ n : ℕ) • x = 0) :
    ∃ y, D.inclusion y = x := by
  let y : T₀ := ⟨D.globalPoints x,⟨n,by rw [← map_nsmul,hx,map_zero]⟩⟩
  exact ⟨y,D.globalPoints.symm_apply_apply x⟩

variable {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
local notation "M₀" => absoluteModule E p C
local notation "H₀" => absoluteRep E p C α

theorem inclusion_action (g : North.GQ) (v : T₀) :
    letI := M₀
    D.inclusion ((H₀) g v) = (A₀).act g (D.inclusion v) := by
  let := M₀
  apply D.globalPoints.injective
  rw [D.global_action,D.inclusion_at,D.inclusion_at,absolute_rep_val]


local notation "Z₀" => cycles (H₀) (𝓝)

def toZ :
    letI := M₀
    (Z₀) →+ (A₀).Z ℚ :=
  letI := M₀
  { toFun := fun z => ⟨fun g => D.inclusion (z.val g),by
      constructor
      · exact ((IsLocallyConstant.iff_eventually_eq z.val).mpr z.property.1).comp D.inclusion
      · intro g h
        have hz : d1 (H₀) z.val = 0 := z.property.2
        have e : (H₀) g (z.val h) - z.val (g*h) + z.val g = 0 := congrFun (congrFun hz g) h
        rw [sub_add_eq_add_sub,sub_eq_zero,add_comm] at e
        exact ((congrArg D.inclusion e.symm).trans (map_add D.inclusion _ _)).trans
          (congrArg (D.inclusion (z.val g) + ·) (D.inclusion_action C g (z.val h)))⟩
    map_zero' := Subtype.ext (funext fun _ => map_zero D.inclusion)
    map_add' := fun x y => Subtype.ext
      (funext fun g => map_add D.inclusion (x.val g) (y.val g)) }

lemma toZ_apply :
    letI := M₀
    ∀ (z : Z₀) (g : North.GQ), (D.toZ C z).val g = D.inclusion (z.val g) := by
  let := M₀
  intro z g
  rfl

theorem toZ_injective :
    letI := M₀
    Injective (D.toZ C) := by
  let := M₀
  intro x y h
  exact Subtype.ext (funext fun g => D.inclusion_injective
    (congrFun (congrArg Subtype.val h) g))

theorem d_iff :
    letI := M₀
    ∀ (v : T₀) (z : Z₀),
      d0 (H₀) v = z.val ↔ (A₀).d ℚ (D.inclusion v) = D.toZ C z := by
  let := M₀
  intro v z
  have eq (g : North.GQ) :
      D.inclusion (d0 (H₀) v g) = ((A₀).d ℚ (D.inclusion v)).val g := by
    change D.inclusion ((H₀) g v - v) = (A₀).act g (D.inclusion v) - D.inclusion v
    rw [map_sub,D.inclusion_action C]
  constructor
  · intro h
    exact Subtype.ext (funext fun g => (eq g).symm.trans
      (congrArg D.inclusion (congrFun h g)))
  · intro h
    exact funext fun g => D.inclusion_injective
      ((eq g).trans (congrFun (congrArg Subtype.val h) g))

variable (n : ℕ)
local notation "Z₁" => SAV.AbVar.Zn (A₀) ℚ (p.val ^ n)

theorem toZ_full (x : Z₁) :
    letI := M₀
    ∃ z : Z₀, D.toZ C z = x.val := by
  let := M₀
  have hx (g : North.GQ) : (p.val ^ n : ℕ) • x.val.val g = 0 :=
    congrFun (congrArg Subtype.val (show (p.val ^ n : ℕ) • x.val = 0 from x.property)) g
  choose z hz using fun g => D.inclusion_of_bound (hx g)
  have lc : LC₁ (𝓝) z := by
    intro g
    filter_upwards [x.val.property.1.eventually_eq g] with h e
    exact D.inclusion_injective ((hz h).trans (e.trans (hz g).symm))
  have cyc : d1 (H₀) z = 0 := by
    funext g h
    change (H₀) g (z h) - z (g*h) + z g = 0
    apply D.inclusion_injective
    erw [map_add,map_sub,D.inclusion_action C,hz,hz,hz,x.val.property.2,map_zero]
    abel
  exact ⟨⟨z,lc,cyc⟩,Subtype.ext (funext hz)⟩

def fromZn :
    letI := M₀
    (Z₁) →+ (Z₀) :=
  letI := M₀
  AddMonoidHom.mk' (fun x => (D.toZ_full C n x).choose) (by
    intro x y
    apply D.toZ_injective C
    rw [(D.toZ_full C n (x+y)).choose_spec,map_add,(D.toZ_full C n x).choose_spec,
        (D.toZ_full C n y).choose_spec]
    rfl)

theorem toZ_fromZn (x : Z₁) :
    letI := M₀
    D.toZ C (D.fromZn C n x) = x.val :=
  (D.toZ_full C n x).choose_spec


theorem some_level :
    letI := M₀
    ∀ z : Z₀, ∃ n : ℕ, ∃ x : (A₀).Zn ℚ (p.val^n), D.fromZn C n x = z := by
  let := M₀
  intro z
  obtain ⟨r,h⟩ := absolute_cycle_bound E p C (H₀) z
  have hx : (p.val ^ r : ℕ) • D.toZ C z = 0 := by
    rw [← map_nsmul,show (p.val^r : ℕ) • z = 0 from Subtype.ext (funext h),map_zero]
  let x : (A₀).Zn ℚ (p.val^r) := ⟨D.toZ C z,hx⟩
  exact ⟨r,x,D.toZ_injective C (D.toZ_fromZn C r x)⟩

theorem fromZn_zero (x : Z₁) :
    letI := M₀
    (boundaries (H₀) (𝓝)).mkQ (D.fromZn C n x) = 0 ↔
      ∃ (r : ℕ) (P : P₀), (p.val ^ r : ℕ) • P = 0 ∧ (A₀).d ℚ P = x.val := by
  let := M₀
  rw [FibreSubgroup.class_zero]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨r,hr⟩ := D.inclusion_bound v
    exact ⟨r,_,hr,((D.d_iff C v _).mp hv).trans (D.toZ_fromZn C n x)⟩
  · rintro ⟨r,P,hP,he⟩
    obtain ⟨v,rfl⟩ := D.inclusion_of_bound hP
    exact ⟨v,(D.d_iff C v _).mpr (he.trans (D.toZ_fromZn C n x).symm)⟩

end ECPoints.Global.CyclotomicVariety.Model

#print axioms ECPoints.Global.CyclotomicVariety.Model.toZ_full
#print axioms ECPoints.Global.CyclotomicVariety.Model.some_level
#print axioms ECPoints.Global.CyclotomicVariety.Model.fromZn_zero
