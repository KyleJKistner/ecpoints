import MRField.Release.Bridge.CompactSplit

/-!
# The full low-degree localization row

Identify the image of H¹ localization with the kernel of the
connecting map. Prove exactness at compact H² and ordinary H²
without dimensions, assumptions on scalar classes or duality.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6800

namespace ECPoints.Global.Row
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open ContinuousTail.Extension
open Function Module Filter

variable {k Γ S V : Type*} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
  {μ : Γ →* Module.End k V} {A : Sites Γ S}
  {N : Γ → Filter Γ} {O : ∀ v, A.D v → Filter (A.D v)}
  (G : Diagram A μ N O)

def restrictZ : placeCycles μ N →ₗ[k] localCycles A μ O where
  toFun := restricted G
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def locate : PlaceH1 μ N →ₗ[k] LocalH1 A μ O :=
  (placeBoundaries μ N).mapQ _ (restrictZ G) (by
    rintro x ⟨v,e⟩
    refine ⟨fun _ => v,?_⟩
    change ResidualRows.res A x.val = _
    rw [e]
    rfl)

theorem locate_apply (z : placeCycles μ N) :
    locate G ((placeBoundaries μ N).mkQ z) = localClass A μ O (restricted G z) := rfl

theorem locate_exact : LinearMap.range (locate G) = LinearMap.ker (connecting G) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := (placeBoundaries μ N).mkQ_surjective y
    rw [LinearMap.mem_ker,locate_apply,connecting_apply,class_zero]
    refine ⟨z.val,z.property.1,z.property.2,0,?_⟩
    change ResidualRows.res A z.val - bd A μ 0 = ResidualRows.res A z.val
    funext v g
    simp [bd,d0]
  · obtain ⟨a,rfl⟩ := (localBoundaries A μ O).mkQ_surjective x
    intro ha
    obtain ⟨g,hg,dg,w,hw⟩ := (class_zero G (liftLocal G a)).mp ha
    let z : placeCycles μ N := ⟨g,hg,dg⟩
    refine ⟨(placeBoundaries μ N).mkQ z,(localClass_eq A μ O (restricted G z) a).mpr ⟨w,?_⟩⟩
    change ResidualRows.res A g - a.val = bd A μ w
    change ResidualRows.res A g - bd A μ w = a.val at hw
    rw [← hw,sub_sub_cancel]

theorem exact_mid : LinearMap.range (connecting G) = LinearMap.ker (projection G) := by
  refine le_antisymm (projection_connecting G) ?_
  intro x hx
  obtain ⟨z,rfl⟩ := cls_surjective _ _ x
  obtain ⟨b,hb⟩ := (cls_zero _ _ (toGlobal G z)).mp hx
  let c : CompactZ2 G := ⟨compactD G 0 (b,0),by
    rw [LinearMap.mem_ker]
    exact LinearMap.congr_fun (compactD_comp G 0) (b,0)⟩
  have hc : compactClass G c = 0 := (cls_zero _ _ _).mpr ⟨(b,0),rfl⟩
  let w := z - c
  have hw : w.val.1 = 0 := sub_eq_zero.mpr hb.symm
  have hgl : gl G w.val = 0 := by rw [gl,hw]; rfl
  have hd := ((closed_iff G _).mp w.property).2
  rw [hgl] at hd
  let y : localCycles A μ O := ⟨loc G w.val,loc_lc G w.val,funext hd⟩
  have he : liftLocal G y = w := by
    apply Subtype.ext
    refine Prod.ext hw.symm ?_
    funext v
    apply Subtype.ext
    funext t
    rcases t with ⟨g,⟨⟩⟩
    rfl
  refine ⟨localClass A μ O y,?_⟩
  rw [connecting_apply,he]
  change compactClass G (z-c) = compactClass G z
  exact (map_sub (compactClass G) z c).trans (by rw [hc,sub_zero])

theorem exact_right : LinearMap.range (projection G) = LinearMap.ker (restrictionH2 G) := by
  refine le_antisymm ?_ (projection_lift G)
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,rfl⟩ := cls_surjective _ _ x
  rw [LinearMap.mem_ker]
  funext v
  let y : LinearMap.ker (localD G v 2) := ⟨Extension.res G v 2 z.val.1,by
    have h : globalD G 2 z.val.1 = 0 := LinearMap.mem_ker.mp (toGlobal G z).property
    rw [LinearMap.mem_ker,← res_comm,h,map_zero]⟩
  apply (cls_zero _ _ y).mpr
  refine ⟨z.val.2 v,?_⟩
  exact (sub_eq_zero.mp (show Extension.res G v 2 z.val.1 -
    localD G v 1 (z.val.2 v) = 0 from
    congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp z.property)) v)).symm

theorem connecting_onto (inj : Injective (restrictionH2 G)) : Surjective (connecting G) := by
  rw [← LinearMap.range_eq_top,exact_mid]
  apply top_unique
  intro z _
  apply LinearMap.mem_ker.mpr
  apply inj
  rw [map_zero]
  exact LinearMap.mem_ker.mp (show projection G z ∈ LinearMap.ker (restrictionH2 G) by
    rw [← exact_right]
    exact ⟨z,rfl⟩)

end ECPoints.Global.Row

#print axioms ECPoints.Global.Row.locate_exact
#print axioms ECPoints.Global.Row.connecting_onto
