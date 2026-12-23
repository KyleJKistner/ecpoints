import MRField.Release.Selmer.ArithDualCup

/-!
# Ordinary localization and the connecting map

Construct the segment L¹ → H²_c → H² → L² on the actual quotients,
with the signs of the compact differential. The cup with a connecting
class is the local cup with the restricted global class. In particular
the kernel of the connecting morphism is totally isotropic.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithDual
open Filter Primitive Boundary Bar ResidualRows ContinuousFibre
  ContinuousTail ResidualSplitting ScalarRealization.Compact Subcomplex

variable {k : Type*} [Field k]

section Abstract
variable {U X Y D : Type*} [AddCommGroup U] [Module k U]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup D] [Module k D]

def fromOrdinary (a : U →ₗ[k] X) (b : X →ₗ[k] Y)
    (q : LinearMap.ker b →ₗ[k] D) (h : ∀ x : LinearMap.ker b, ∀ u, a u = x.val → q x = 0) :
    ordinary a b →ₗ[k] D :=
  (image a b).liftQ q (by rintro x ⟨u,hu⟩; exact h x u hu)
end Abstract

variable {W Γ S : Type*} [AddCommGroup W] [Module k W] [Group Γ]
  {N : Γ → Filter Γ} {A : Sites Γ S} {L : Γ →* Module.End k W}
  {O : ∀ v, A.D v → Filter (A.D v)} (G : Diagram A L N O)

def liftLocal : localCycles A L O →ₗ[k] CompactZ2 G where
  toFun x := compactCycle G 0 x.val (c2 k W N).zero_mem x.property.1
    (by funext a b c; simp [d2]) (fun v => congrFun x.property.2 v)
  map_add' x y := Subtype.ext (Prod.ext (add_zero _).symm rfl)
  map_smul' r x := Subtype.ext (Prod.ext (smul_zero r).symm rfl)

def connecting : LocalH1 A L O →ₗ[k] CompactH2 G :=
  (localBoundaries A L O).liftQ (compactClass G ∘ₗ liftLocal G) (by
    rintro x ⟨w,hw⟩
    apply (class_zero G (liftLocal G x)).mpr
    refine ⟨0,(c1 k W N).zero_mem,?_, -w,?_⟩
    · change d1 L 0 = 0
      funext g h
      simp [d1]
    · change res A (0 : Γ → W) - bd A L (-w) = x.val
      rw [hw]
      funext v g
      simp [bd,res,d0,neg_sub]; abel)

theorem connecting_apply (x : localCycles A L O) :
    connecting G (localClass A L O x) = compactClass G (liftLocal G x) := rfl

open ContinuousTail.Extension

def toGlobal : CompactZ2 G →ₗ[k] LinearMap.ker (globalD G 2) where
  toFun z := ⟨z.val.1,congrArg Prod.fst (LinearMap.mem_ker.mp z.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def projection : CompactH2 G →ₗ[k] H2 G :=
  fromOrdinary (compactD G 0) (compactD G 1)
    (cls (globalD G 1) (globalD G 2) ∘ₗ toGlobal G) (by
      intro x u hu
      exact (cls_zero _ _ (toGlobal G x)).mpr ⟨u.1,congrArg Prod.fst hu⟩)

theorem projection_apply (z : CompactZ2 G) :
    projection G (compactClass G z) = cls (globalD G 1) (globalD G 2) (toGlobal G z) := rfl

theorem projection_connecting : LinearMap.range (connecting G) ≤ LinearMap.ker (projection G) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,rfl⟩ := (localBoundaries A L O).mkQ_surjective x
  rw [LinearMap.mem_ker,show (localBoundaries A L O).mkQ = localClass A L O from rfl,
    connecting_apply,projection_apply]
  exact (cls_zero _ _ _).mpr ⟨0,map_zero (globalD G 1)⟩

theorem projection_lift : LinearMap.ker (restrictionH2 G) ≤ LinearMap.range (projection G) := by
  intro x hx
  obtain ⟨u,rfl⟩ := cls_surjective (globalD G 1) (globalD G 2) x
  have h (v : S) : ∃ a, localD G v 1 a = Extension.res G v 2 u.val := by
    let t : LinearMap.ker (localD G v 2) := ⟨Extension.res G v 2 u.val,by
      rw [LinearMap.mem_ker,← res_comm,LinearMap.mem_ker.mp u.property,map_zero]⟩
    exact (cls_zero (localD G v 1) _ t).mp (congrFun (LinearMap.mem_ker.mp hx) v)
  choose a ha using h
  let z : CompactZ2 G := ⟨(u.val,a),Prod.ext (LinearMap.mem_ker.mp u.property)
    (funext (fun v => sub_eq_zero.mpr (ha v).symm))⟩
  exact ⟨compactClass G z,rfl⟩

variable [StarRing k] [TrivialStar k] {f : Translation.Form k W} {χ : Γ →* k}
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)
  {tr : A.Top k →ₗ[k] k} (kill : Descends A χ tr N O)

def restricted (x : placeCycles L N) : localCycles A L O :=
  ⟨ResidualRows.res A x.val,G.res1 x.property.1,funext (res_closed x)⟩

theorem connecting_cup (x : localCycles A L O) (y : placeCycles L N) :
    localAdjoint G.action kill sim (localClass A L O x) (localClass A L O (restricted G y)) =
      tr (table G f (liftLocal G x) y) := by
  rw [localAdjoint_apply,tate]
  apply congrArg tr
  refine Prod.ext ?_ rfl
  change 0 = cup21 f L 0 y.val
  funext g h i
  simp [cup21]

theorem connecting_isotropic (x : LocalH1 A L O) (hx : x ∈ LinearMap.ker (connecting G))
    (y : LocalH1 A L O) (hy : y ∈ LinearMap.ker (connecting G)) :
    localAdjoint G.action kill sim x y = 0 := by
  obtain ⟨a,rfl⟩ := (localBoundaries A L O).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (localBoundaries A L O).mkQ_surjective y
  obtain ⟨g,hg,dg,w,hw⟩ := (class_zero G (liftLocal G b)).mp hy
  let z : placeCycles L N := ⟨g,hg,dg⟩
  have e : localClass A L O (restricted G z) = localClass A L O b :=
    (localClass_eq A L O _ _).mpr ⟨w,by
      change ResidualRows.res A g - b.val = bd A L w
      change ResidualRows.res A g - bd A L w = b.val at hw
      rw [← hw,sub_sub_cancel]⟩
  change localAdjoint G.action kill sim (localClass A L O a) (localClass A L O b) = 0
  rw [← e,connecting_cup]
  apply zero_on_B kill
  apply (cycleCup_zero G sim (liftLocal G a) z).mp
  change compactCup G sim (compactClass G (liftLocal G a)) ((placeBoundaries L N).mkQ z) = 0
  rw [show compactClass G (liftLocal G a) = 0 from hx,map_zero]
  rfl

end Selmer.ArithDual
#print axioms Selmer.ArithDual.projection_connecting
#print axioms Selmer.ArithDual.projection_lift
#print axioms Selmer.ArithDual.connecting_isotropic
