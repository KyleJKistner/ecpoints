import MRField.Release.Selmer.Surj
import MRField.Release.Selmer.RowsPlaces

/-!
# Compact support with the unmodified local terms

We relate the compact bar complex in arbitrary degree to the curried
cochains of the residual arithmetic pairing. In particular its quotient
in degree two has exactly the expected representatives and boundaries.
In degree three we identify the obstruction to vanishing, assuming only
global cohomological dimension in this degree.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.ArithDual
open Filter Primitive Boundary Bar ResidualRows ContinuousFibre
  ContinuousTail ResidualSplitting

variable {k W Γ S : Type*} [Field k] [AddCommGroup W] [Module k W]
  {N : Γ → Filter Γ}

def unpack1 (a : Co k W N 1) (g : Γ) := a.val (g,PUnit.unit)

theorem unpack1_lc (a : Co k W N 1) : LC₁ N (unpack1 a) := by
  intro g
  have ht : Tendsto (fun h : Γ => ((h,PUnit.unit) : Args Γ 1))
      (N g) (argFilter N 1 (g,PUnit.unit)) :=
    both tendsto_id (tendsto_pure.mpr (Eventually.of_forall fun _ => rfl))
  exact ht.eventually (a.property _)

def pack1 (k : Type*) [Field k] [Module k W] (a : Γ → W) (ha : LC₁ N a) :
    Co k W N 1 :=
  ⟨fun t => a t.1,fun t => (show Tendsto Prod.fst (argFilter N 1 t)
    (N t.1) from first).eventually (ha t.1)⟩

variable [Group Γ] {A : Sites Γ S} {L : Γ →* Module.End k W}
  {O : ∀ v, A.D v → Filter (A.D v)} (G : Diagram A L N O)

section Abstract
variable {X Y D : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup D] [Module k D] (a : X →ₗ[k] Y) (b : Y →ₗ[k] D)

def cls : LinearMap.ker b →ₗ[k] ordinary a b := (image a b).mkQ

theorem cls_zero (z : LinearMap.ker b) : cls a b z = 0 ↔ ∃ x, a x = z.val :=
  Submodule.Quotient.mk_eq_zero _

theorem cls_surjective : Function.Surjective (cls a b) := (image a b).mkQ_surjective

theorem subsingleton_of_exact (h : ∀ y, b y = 0 → ∃ x, a x = y) :
    Subsingleton (ordinary a b) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨z,rfl⟩ := cls_surjective a b x
  obtain ⟨w,rfl⟩ := cls_surjective a b y
  exact ((cls_zero a b z).mpr (h z.val z.property)).trans
    ((cls_zero a b w).mpr (h w.val w.property)).symm

end Abstract

abbrev CompactZ2 := LinearMap.ker (compactD G 1)
abbrev CompactB2 := image (compactD G 0) (compactD G 1)
abbrev CompactH2 := ordinary (compactD G 0) (compactD G 1)
abbrev compactClass := cls (compactD G 0) (compactD G 1)

def gl (z : CompactCo G 1) : Γ → Γ → W := unpack2 z.1.val
def loc (z : CompactCo G 1) : AtOne A W := fun v => unpack1 (z.2 v)

theorem gl_lc (z : CompactCo G 1) : LC₂ N (gl G z) := unpack2_lc z.1.property
theorem loc_lc (z : CompactCo G 1) (v : S) : LC₁ (O v) (loc G z v) :=
  unpack1_lc (z.2 v)

theorem closed_iff (z : CompactCo G 1) :
    z ∈ CompactZ2 G ↔ d2 L (gl G z) = 0 ∧
      ∀ v, d1 (L.comp (A.loc v)) (loc G z v) = A.restrict₂ (gl G z) v := by
  have glob (a b c : Γ) :
      (compactD G 1 z).1.val (a,b,c,PUnit.unit) = d2 L (gl G z) a b c := by
    change bar L 2 z.1.val (a,b,c,PUnit.unit) = _
    simp only [bar,internal,d2,gl,unpack2]
    abel
  have localEq (v : S) (a b : A.D v) :
      ((compactD G 1 z).2 v).val (a,b,PUnit.unit) =
        A.restrict₂ (gl G z) v a b - d1 (L.comp (A.loc v)) (loc G z v) a b := by
    change z.1.val (A.loc v a,A.loc v b,PUnit.unit) -
      bar (L.comp (A.loc v)) 1 (z.2 v).val (a,b,PUnit.unit) = _
    simp only [Sites.restrict₂,gl,unpack2,d1,loc,unpack1,bar,internal]
    abel
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    constructor
    · funext a b c
      rw [← glob,h]
      rfl
    · intro v
      funext a b
      symm
      apply sub_eq_zero.mp
      rw [← localEq,h]
      rfl
  · rintro ⟨hg,hl⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext t
      rcases t with ⟨a,b,c,⟨⟩⟩
      rw [glob,hg]
      rfl
    · funext v
      apply Subtype.ext
      funext t
      rcases t with ⟨a,b,⟨⟩⟩
      rw [localEq,hl,sub_self]
      rfl

def compactCycle (c : Γ → Γ → W) (h : AtOne A W)
    (hc : LC₂ N c) (hh : ∀ v, LC₁ (O v) (h v))
    (dc : d2 L c = 0) (dh : ∀ v, d1 (L.comp (A.loc v)) (h v) = A.restrict₂ c v) :
    CompactZ2 G :=
  ⟨(⟨pack2 c,pack2_lc hc⟩,fun v => pack1 k (h v) (hh v)),
    (closed_iff G _).mpr ⟨dc,dh⟩⟩

theorem boundary (u : CompactCo G 0) :
    gl G (compactD G 0 u) = d1 L (unpack1 u.1) ∧
    loc G (compactD G 0 u) = res A (unpack1 u.1) -
      bd A L (fun v => (u.2 v).val PUnit.unit) := by
  refine ⟨?_,rfl⟩
  funext a b
  change bar L 1 u.1.val (a,b,PUnit.unit) = _
  simp only [bar,internal,d1,unpack1]
  abel

theorem class_zero (z : CompactZ2 G) :
    compactClass G z = 0 ↔ ∃ g, LC₁ N g ∧ d1 L g = gl G z.val ∧
      ∃ w, res A g - bd A L w = loc G z.val := by
  rw [compactClass,cls_zero]
  constructor
  · rintro ⟨u,hu⟩
    change compactD G 0 u = z.val at hu
    rw [← hu]
    exact ⟨_,unpack1_lc u.1,(boundary G u).1.symm,_,(boundary G u).2.symm⟩
  · rintro ⟨g,hg,dg,w,dw⟩
    let u : CompactCo G 0 := (pack1 k g hg,fun v =>
      ⟨fun _ => w v,fun _ => Eventually.of_forall fun _ => rfl⟩)
    have e : gl G (compactD G 0 u) = gl G z.val := (boundary G u).1.trans dg
    have h : loc G (compactD G 0 u) = loc G z.val := (boundary G u).2.trans dw
    refine ⟨u,Prod.ext (Subtype.ext ?_) ?_⟩
    · funext t
      rcases t with ⟨a,b,⟨⟩⟩
      exact congrFun (congrFun e a) b
    · funext v
      apply Subtype.ext
      funext t
      rcases t with ⟨a,⟨⟩⟩
      exact congrFun (congrFun h v) a

open ContinuousTail.Extension

set_option maxHeartbeats 900000 in
/-- Once global H³ vanishes, the end of the ordinary restriction
sequence identifies the only obstruction to compact H³ vanishing. -/
theorem top_iff (cd : Subsingleton (ordinary (globalD G 2) (globalD G 3))) :
    Subsingleton (CompactH3 G) ↔ Function.Surjective (restrictionH2 G) := by
  refine ⟨surjective_of_compactH3 G,fun onto => ?_⟩
  apply subsingleton_of_exact
  intro z dz
  obtain ⟨a,ha⟩ := vanishes_of_subsingleton cd z.1 (congrArg Prod.fst dz)
  let w (v : S) := Extension.res G v 2 a - z.2 v
  have hw (v : S) : localD G v 2 (w v) = 0 := by
    unfold w
    rw [map_sub,← res_comm,ha]
    exact congrFun (congrArg Prod.snd dz) v
  obtain ⟨b,c,hb,hc⟩ := representatives G onto w hw
  refine ⟨(a - b, -c),Prod.ext ?_ ?_⟩
  · change globalD G 2 (a-b) = z.1
    rw [map_sub,ha,hb,sub_zero]
  · funext v
    change Extension.res G v 2 (a-b) - localD G v 1 (-c v) = z.2 v
    have h : Extension.res G v 2 b - localD G v 1 (c v) =
        Extension.res G v 2 a - z.2 v := hc v
    rw [map_sub,map_neg,sub_neg_eq_add]
    calc
      _ = Extension.res G v 2 a - (Extension.res G v 2 b - localD G v 1 (c v)) := by abel
      _ = _ := by rw [h,sub_sub_cancel]

theorem top_of_restriction (cd : Subsingleton (ordinary (globalD G 2) (globalD G 3)))
    (onto : Function.Surjective (restrictionH2 G)) : TopDuality G :=
  ⟨0,fun {_ _} _ => ((top_iff G cd).mpr onto).elim _ _⟩

end Selmer.ArithDual
#print axioms Selmer.ArithDual.closed_iff
#print axioms Selmer.ArithDual.class_zero
#print axioms Selmer.ArithDual.top_iff
#print axioms Selmer.ArithDual.top_of_restriction
