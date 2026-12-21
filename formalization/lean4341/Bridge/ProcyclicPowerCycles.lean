import Bridge.ProcyclicPowerEquiv

/-!
# Uniform finite levels of continuous primary cocycles

A finite level of the SAV model is sent to the actual signed cocycles,
before taking cohomology. Every signed cocycle occurs at some level.
Its class vanishes precisely when the original finite-level cocycle
has a primitive killed by a possibly larger power of p.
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

theorem inclusion_action (g : North.GQ) (v : T₀) :
    D.inclusion ((H₀) g v) = (A₀).act g (D.inclusion v) := by
  apply D.globalPoints.injective
  rw [D.global_action,D.inclusion_at,D.inclusion_at,RelativeTwist.rep_val]


local notation "Z₀" => cycles (H₀) (𝓝)

def toZ :
    (Z₀) →+ (A₀).Z ℚ :=
  { toFun := fun z => ⟨fun g => D.inclusion (z.val g),by
      constructor
      · exact ((IsLocallyConstant.iff_eventually_eq z.val).mpr z.property.1).comp D.inclusion
      · intro g h
        have hz : d1 (H₀) z.val = 0 := z.property.2
        have e : (H₀) g (z.val h) - z.val (g*h) + z.val g = 0 := congrFun (congrFun hz g) h
        rw [sub_add_eq_add_sub,sub_eq_zero,add_comm ((H₀) g (z.val h))] at e
        exact ((congrArg D.inclusion e.symm).trans (map_add D.inclusion _ _)).trans
          (congrArg (D.inclusion (z.val g) + ·) (D.inclusion_action g (z.val h)))⟩
    map_zero' := Subtype.ext (funext fun _ => map_zero D.inclusion)
    map_add' := fun x y => Subtype.ext
      (funext fun g => map_add D.inclusion (x.val g) (y.val g)) }

lemma toZ_apply :
    ∀ (z : Z₀) (g : North.GQ), (D.toZ z).val g = D.inclusion (z.val g) := by
  intro z g
  rfl

theorem toZ_injective :
    Injective (D.toZ) := by
  intro x y h
  exact Subtype.ext (funext fun g => D.inclusion_injective
    (congrFun (congrArg Subtype.val h) g))

theorem d_iff :
    ∀ (v : T₀) (z : Z₀),
      d0 (H₀) v = z.val ↔ (A₀).d ℚ (D.inclusion v) = D.toZ z := by
  intro v z
  have eq (g : North.GQ) :
      D.inclusion (d0 (H₀) v g) = ((A₀).d ℚ (D.inclusion v)).val g := by
    change D.inclusion ((H₀) g v - v) = (A₀).act g (D.inclusion v) - D.inclusion v
    rw [map_sub,D.inclusion_action]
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
    ∃ z : Z₀, D.toZ z = x.val := by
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
    erw [map_add,map_sub,D.inclusion_action,hz,hz,hz,x.val.property.2,map_zero]
    abel
  exact ⟨⟨z,lc,cyc⟩,Subtype.ext (funext hz)⟩

def fromZn :
    (Z₁) →+ (Z₀) :=
  AddMonoidHom.mk' (fun x => (D.toZ_full n x).choose) (by
    intro x y
    apply D.toZ_injective
    rw [(D.toZ_full n (x+y)).choose_spec,map_add,(D.toZ_full n x).choose_spec,
        (D.toZ_full n y).choose_spec]
    rfl)

theorem toZ_fromZn (x : Z₁) :
    D.toZ (D.fromZn n x) = x.val :=
  (D.toZ_full n x).choose_spec


theorem some_level :
    ∀ z : Z₀, ∃ n : ℕ, ∃ x : (A₀).Zn ℚ (p.val^n), D.fromZn n x = z := by
  intro z
  have prim (y : T₀) : ∃ u : ℕ, (p.val : ℤ) ^ u • y = 0 := by
    obtain ⟨u,hu⟩ := y.property
    exact ⟨u,by rw [← Nat.cast_pow,natCast_zsmul]; exact Subtype.ext hu⟩
  obtain ⟨r,hr⟩ := Wild.bounded (Twist.compact North.GQ) prim z.property.1
  have h (g : North.GQ) : (p.val^r : ℕ) • z.val g = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ,Nat.cast_pow]
    exact hr g
  have hx : (p.val ^ r : ℕ) • D.toZ z = 0 := by
    rw [← map_nsmul,show (p.val^r : ℕ) • z = 0 from Subtype.ext (funext h),map_zero]
  let x : (A₀).Zn ℚ (p.val^r) := ⟨D.toZ z,hx⟩
  exact ⟨r,x,D.toZ_injective (D.toZ_fromZn r x)⟩

theorem fromZn_zero (x : Z₁) :
    (boundaries (H₀) (𝓝)).mkQ (D.fromZn n x) = 0 ↔
      ∃ (r : ℕ) (P : P₀), (p.val ^ r : ℕ) • P = 0 ∧ (A₀).d ℚ P = x.val := by
  rw [FibreSubgroup.class_zero]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨r,hr⟩ := D.inclusion_bound v
    exact ⟨r,_,hr,((D.d_iff v _).mp hv).trans (D.toZ_fromZn n x)⟩
  · rintro ⟨r,P,hP,he⟩
    obtain ⟨v,rfl⟩ := D.inclusion_of_bound hP
    exact ⟨v,(D.d_iff v _).mpr (he.trans (D.toZ_fromZn n x).symm)⟩

end ECPoints.Global.RelativeVariety.Model

#print axioms ECPoints.Global.RelativeVariety.Model.toZ_full
#print axioms ECPoints.Global.RelativeVariety.Model.some_level
#print axioms ECPoints.Global.RelativeVariety.Model.fromZn_zero
