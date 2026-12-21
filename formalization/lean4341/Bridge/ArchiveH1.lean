import Bridge.CurveRecord
import Bridge.FiniteLevel

/-!
# Continuous residual H¹ in the archive and in SAV

Use the actual residual frame on the projective curve. The comparison
uses all continuous cocycles on both sides and identifies the kernels
of the two quotient maps.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

namespace ECPoints.Curve
open SAV Function
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open Selmer Primitive Bar FibreSubgroup
open scoped Topology ECPoints.Tate
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

local notation "V" => Leaf p
local notation "U" => Record.Cycle E p

def residualPoint : V →+ geometric E :=
  ((p.val : AddMonoid.End (geometric E)).ker.subtype).comp
    (schemeData E p).first.toAddMonoidHom

theorem residual_inj : Injective (residualPoint E p) := by
  intro v w e
  exact (schemeData E p).first.injective (Subtype.ext e)

theorem residual_killed (x : V) : p.val • residualPoint E p x = 0 := by
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul,map_zero]

theorem residual_point_full (P : geometric E) (h : p.val • P = 0) :
    ∃ x, residualPoint E p x = P := by
  have hP : P ∈ (p.val : AddMonoid.End (geometric E)).ker := by
    exact (AddMonoid.End.natCast_apply p.val P).trans h
  obtain ⟨x,e⟩ := (schemeData E p).first.surjective ⟨P,hP⟩
  exact ⟨x,congrArg Subtype.val e⟩

theorem residual_act (g : GQ) (x : V) :
    (variety E).act g (residualPoint E p x) = residualPoint E p (residual E p g x) :=
  geometric_action E p g x

def savCycle (x : U) : (variety E).Z ℚ :=
  ⟨fun g => residualPoint E p (x.val g),by
    constructor
    · exact ((IsLocallyConstant.iff_eventually_eq x.val).mpr x.property.1).comp _
    · intro g h
      have e : x.val (g*h) = x.val g + residual E p g (x.val h) :=
        Record.values_mul E p (fun _ : Unit => x) g h ()
      beta_reduce
      erw [e,map_add,residual_act]⟩

def toZn : U →+ (variety E).Zn ℚ p.val where
  toFun x := ⟨savCycle E p x,by
    change p.val • savCycle E p x = 0
    apply Subtype.ext
    funext g
    exact residual_killed E p _⟩
  map_zero' := by
    apply Subtype.ext
    apply Subtype.ext
    funext _
    exact map_zero (residualPoint E p)
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact map_add (residualPoint E p) (x.val g) (y.val g)

theorem sav_cycle_onto : Surjective (toZn E p) := by
  intro z
  have hz (g : GQ) : p.val • z.val.val g = 0 :=
    congrFun (congrArg Subtype.val (show p.val • z.val = 0 from z.property)) g
  choose x hx using fun g => residual_point_full E p (z.val.val g) (hz g)
  have lc : LC₁ (𝓝) x := by
    intro g
    filter_upwards [z.val.property.1.eventually_eq g] with h e
    exact residual_inj E p ((hx h).trans (e.trans (hx g).symm))
  have cyc : d1 (residual E p) x = 0 := by
    funext g h
    change residual E p g (x h) - x (g*h) + x g = 0
    apply residual_inj E p
    erw [map_add,map_sub,← residual_act,hx,hx,hx,z.val.property.2,map_zero]
    abel
  refine ⟨⟨x,lc,cyc⟩,Subtype.ext (Subtype.ext ?_)⟩
  exact funext hx

def savClass : U →+ (variety E).Hn ℚ p.val :=
  ((variety E).mkHn ℚ p.val).comp (toZn E p)

theorem sav_class_kernel (x : U) :
    savClass E p x = 0 ↔ x ∈ boundaries (residual E p) (𝓝) := by
  change (variety E).mkHn ℚ p.val (toZn E p x) = 0 ↔ ∃ v, d0 (residual E p) v = x.val
  rw [AbVar.mkHn_eq_zero]
  constructor
  · rintro ⟨P,hP,e⟩
    obtain ⟨v,rfl⟩ := residual_point_full E p P hP
    refine ⟨v,?_⟩
    funext g
    apply residual_inj E p
    rw [d0,map_sub,← residual_act]
    exact congrFun (congrArg Subtype.val e) g
  · rintro ⟨v,hv⟩
    refine ⟨residualPoint E p v,residual_killed E p v,Subtype.ext ?_⟩
    funext g
    change (variety E).act g (residualPoint E p v) - residualPoint E p v =
      residualPoint E p (x.val g)
    rw [← hv]
    change _ = residualPoint E p (residual E p g v - v)
    erw [map_sub,residual_act]

def intoSAV : residualH1 E p →+ (variety E).Hn ℚ p.val :=
  QuotientAddGroup.lift (boundaries (residual E p) (𝓝)).toAddSubgroup (savClass E p)
    (fun x hx => (sav_class_kernel E p x).mpr hx)

def archiveH1 : residualH1 E p ≃+ (variety E).Hn ℚ p.val :=
  AddEquiv.ofBijective (intoSAV E p) (by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x
      obtain ⟨z,rfl⟩ := (boundaries (residual E p) (𝓝)).mkQ_surjective x
      exact fun h => (Submodule.Quotient.mk_eq_zero _).mpr ((sav_class_kernel E p z).mp h)
    · intro x
      obtain ⟨z,rfl⟩ := (variety E).mkHn_surjective ℚ p.val x
      obtain ⟨w,rfl⟩ := sav_cycle_onto E p z
      exact ⟨(boundaries (residual E p) (𝓝)).mkQ w,rfl⟩)

theorem archiveH1_mk (x : U) :
    archiveH1 E p ((boundaries (residual E p) (𝓝)).mkQ x) =
      (variety E).mkHn ℚ p.val (toZn E p x) := rfl

end ECPoints.Curve

#print axioms ECPoints.Curve.archiveH1
