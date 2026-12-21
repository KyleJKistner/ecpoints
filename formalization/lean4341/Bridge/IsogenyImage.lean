import Bridge.UniformIndex
import Selmer.WildPoints
import Mathlib.RepresentationTheory.Invariants

/-!
# The Kummer image for a geometric isogeny

Use the archived Division and geometric_cycle. With zero scalar on the
given representation the embedding identifies it with the kernel, and
the image in continuous H¹ is exactly the quotient of the rational points
by the given isogeny. This applies to rotation minus one as well as to
integer multiplication.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
namespace ECPoints.PadicChart
open Filter

open Selmer Selmer.KummerPreimage Primitive Bar ContinuousFibre FibreSubgroup
open KummerPreimage.Wild

namespace Uniform

variable {G R D A : Type*} [Group G] [CommRing R] [AddCommGroup D] [Module R D]
    [AddCommGroup A] {J : G →* Module.End R D} {M : G →* AddMonoid.End A}
    {N : G → Filter G} {E : KummerPreimage.Embedding J M} (F : Division (0 : R) N E)

lemma kill (x : D) : F.φ (E.i x) = 0 := by rw [F.scalar,zero_smul,map_zero]

def fixed : (Representation.invariants J) ≃+ F.rationalMap.ker := by
  let j : Representation.invariants J →+ F.rationalMap.ker :=
    AddMonoidHom.mk' (fun v => ⟨⟨E.i v.val,fun g => by rw [← E.act,v.property g]⟩,
      AddMonoidHom.mem_ker.mpr (Subtype.ext (kill F _))⟩)
      (fun x y => Subtype.ext (Subtype.ext (map_add E.i x.val y.val)))
  refine AddEquiv.ofBijective j ⟨?_,?_⟩
  · intro x y h
    exact Subtype.ext (E.injective (congrArg (fun z : F.rationalMap.ker => z.val.val) h))
  · intro y
    obtain ⟨v,hv⟩ := F.kernel y.val.val
      (congrArg Subtype.val (AddMonoidHom.mem_ker.mp y.property))
    have h (g : G) : J g v = v :=
      E.injective (by rw [E.act,hv,y.val.property g])
    exact ⟨⟨v,h⟩,Subtype.ext (Subtype.ext hv)⟩

local notation "Z" => cycles J N
local notation "P" => Submodule.mkQ (boundaries J N)
local notation "H" => H1 J N

lemma lift (x : rational M) :
    ∃ z : Z, ∃ y : A, F.φ y = x.val ∧ E.i ∘ z.val = delta M y := by
  obtain ⟨y,hy⟩ := F.onto x.val
  obtain ⟨z,hz⟩ := F.geometric_cycle y (fun g => F.kernel _
    (by rw [delta,map_sub,F.commute,hy,x.property g,sub_self]))
  exact ⟨z,y,hy,hz⟩

include F in
lemma unique {a b : A} {x y : Z} (h : F.φ a = F.φ b)
    (hx : E.i ∘ x.val = delta M a) (hy : E.i ∘ y.val = delta M b) : P x = P y := by
  obtain ⟨v,hv⟩ := F.kernel (a-b) (by rw [map_sub,h,sub_self])
  apply (class_eq _ _).mpr
  refine ⟨v,funext fun g => E.injective ?_⟩
  have hx' : E.i (x.val g) = M g a - a := congrFun hx g
  have hy' : E.i (y.val g) = M g b - b := congrFun hy g
  rw [d0,Pi.sub_apply,map_sub,map_sub,E.act,hv,map_sub,hx',hy']
  abel

def connect : rational M →+ H :=
  AddMonoidHom.mk' (fun x => P (lift F x).choose) (by
    intro x y
    obtain ⟨a,ha,hx⟩ := (lift F x).choose_spec
    obtain ⟨b,hb,hy⟩ := (lift F y).choose_spec
    obtain ⟨c,hc,hz⟩ := (lift F (x+y)).choose_spec
    rw [← map_add]
    refine unique F (b := a+b) (by rw [map_add,ha,hb,hc]; rfl) hz ?_
    funext g
    change E.i ((lift F x).choose.val g + (lift F y).choose.val g) = _
    rw [map_add,show E.i ((lift F x).choose.val g) = _ from congrFun hx g,
      show E.i ((lift F y).choose.val g) = _ from congrFun hy g]
    simp only [delta,map_add]
    abel)

lemma connect_kernel : (connect F).ker = F.rationalMap.range := by
  ext x
  rw [AddMonoidHom.mem_ker]
  obtain ⟨a,ha,hx⟩ := (lift F x).choose_spec
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (class_zero _).mp (show P (lift F x).choose = 0 from h)
    have hm : a-E.i v ∈ rational M := by
      intro g
      have e : E.i ((lift F x).choose.val g) = M g a - a := congrFun hx g
      rw [← hv,d0,map_sub,E.act] at e
      rw [map_sub]
      rw [sub_eq_iff_eq_add.mp e.symm]
      abel
    exact ⟨⟨_,hm⟩,Subtype.ext (show F.φ (a-E.i v) = x.val by rw [map_sub,kill,sub_zero,ha])⟩
  · rintro ⟨y,hy⟩
    change P (lift F x).choose = 0
    rw [← map_zero P]
    exact unique F (b := y.val) (ha.trans (congrArg Subtype.val hy).symm) hx
      (funext fun g => by change E.i 0 = M g y.val - y.val; rw [map_zero,y.property g,sub_self])

lemma connect_range : (connect F).range = kummer E N := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,_,ha⟩ := (lift F x).choose_spec
    exact ⟨_,rfl,a,ha.symm⟩
  · rintro ⟨u,rfl,a,ha⟩
    have hm : F.φ a ∈ rational M := by
      intro g
      have e : M g a - a = E.i (u.val g) := congrFun ha g
      rw [← sub_eq_zero,← F.commute,← map_sub,e,kill]
    obtain ⟨b,hb,hu⟩ := (lift F ⟨_,hm⟩).choose_spec
    exact ⟨⟨_,hm⟩,unique F hb hu ha.symm⟩

def imageEquiv : Index.cokernel F.rationalMap ≃+ kummer E N :=
  (QuotientAddGroup.quotientAddEquivOfEq (connect_kernel F).symm).trans
    ((QuotientAddGroup.quotientKerEquivRange (connect F)).trans
      (AddEquiv.addSubgroupCongr (connect_range F)))

include F in
theorem kummer_card {p d : ℕ} (V : PointLattice (rational M) p d) (hp : 1 < p)
    (ram : ∃ u : rational M ≃+ rational M, ∀ x, (F.rationalMap ^ (p-1)) x = p • u x) :
    Nat.card (kummer E N) = p ^ d * Nat.card (Representation.invariants J) := by
  have e := (index_power V hp _ ram 1).2.2
  rw [pow_one,mul_one] at e
  rw [← Nat.card_congr (imageEquiv F).toEquiv,Nat.card_congr (fixed F).toEquiv]
  exact e

end Uniform
end ECPoints.PadicChart

#print axioms ECPoints.PadicChart.Uniform.imageEquiv
#print axioms ECPoints.PadicChart.Uniform.kummer_card
