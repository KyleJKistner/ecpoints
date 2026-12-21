import Bridge.ProcyclicFirstRank
import Bridge.ProcyclicSecondRank

/-!
# Transporting the scalar counts to the OAI cohomology types

For a topological group isomorphism and a trivialized scalar action
on the source, the comparison in degree two is the identity on
values, with the arguments transported. The same convention transports
the additive characters in degree one.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5500
namespace ECPoints.Global.Procyclic.Defect
open OAI.NumberTheory.Transcendence Arith Arith.LocalCoh
open Selmer Selmer.Primitive Selmer.ScalarRealization
open Function Module Cyclic
open scoped Topology

section Transport
variable {G U k : Type} [Group G] [Group U] [TopologicalSpace G] [TopologicalSpace U]
  [Field k] (e : G ≃ₜ* U)

def pushOne (k : Type) [Field k] : Z (trivR k G) →ₗ[k] Z (trivR k U) where
  toFun z := ⟨z.val ∘ e.symm,z.property.1.comp_continuous e.symm.continuous,fun g h => by
    simp only [comp_apply,map_mul]
    exact z.property.2 _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def oneEquiv (k : Type) [Field k] : Z (trivR k G) ≃ₗ[k] Z (trivR k U) :=
  LinearEquiv.ofLinearMap (pushOne e k) (pushOne e.symm k)
    (LinearMap.ext fun x => Subtype.ext (funext fun g =>
      congrArg x.val (e.apply_symm_apply g)))
    (LinearMap.ext fun x => Subtype.ext (funext fun g =>
      congrArg x.val (e.symm_apply_apply g)))

variable {χ : G →* k} (C : Conditions χ (𝓝)) (fix : ∀ g, χ g = 1)

def pushTwo : cycles χ (𝓝) →ₗ[k] Z2 (trivR k U) where
  toFun z := ⟨fun g h => z.val (e.symm g) (e.symm h),by
    obtain ⟨lc,hd⟩ := mem_cycles.mp z.property
    refine ⟨((ECPoints.LocalCup.lc_iff _).mp lc).comp_continuous
      ((e.symm.continuous.comp continuous_fst).prodMk
        (e.symm.continuous.comp continuous_snd)),?_⟩
    intro g h i
    have m := congrFun (congrFun (congrFun hd (e.symm g)) (e.symm h)) (e.symm i)
    rw [Boundary.d₂,fix,one_mul,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,
      sub_add_eq_add_sub,sub_sub,sub_eq_zero] at m
    simp only [map_mul]
    exact m⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pushTwo_surjective : Surjective (pushTwo e fix) := by
  intro z
  have lc : LC₂ (𝓝) (fun g h : G => z.val (e g) (e h)) :=
    (ECPoints.LocalCup.lc_iff _).mpr (z.property.1.comp_continuous
      ((e.continuous.comp continuous_fst).prodMk (e.continuous.comp continuous_snd)))
  refine ⟨⟨_,mem_cycles.mpr ⟨lc,?_⟩⟩,Subtype.ext (funext₂ fun g h => ?_)⟩
  · funext g h i
    simp only [Boundary.d₂,fix,one_mul,map_mul,Pi.zero_apply,
      sub_add_eq_add_sub,sub_sub,sub_eq_zero]
    exact z.property.2 _ _ _
  · change z.val (e (e.symm g)) (e (e.symm h)) = z.val g h
    rw [e.apply_symm_apply,e.apply_symm_apply]

theorem pushTwo_zero (z : cycles χ (𝓝)) :
    C.cls z = 0 ↔ LocalCoh.cls (trivR k U) (pushTwo e fix z) = 0 := by
  rw [C.cls_zero,LocalCoh.cls_eq_zero]
  constructor
  · rintro ⟨b,hb,db⟩
    refine ⟨b ∘ e.symm,((IsLocallyConstant.iff_eventually_eq _).mpr hb).comp_continuous
      e.symm.continuous,funext₂ fun g h => ?_⟩
    change b (e.symm h) - b (e.symm (g*h)) + b (e.symm g) =
      z.val (e.symm g) (e.symm h)
    rw [map_mul,← db,d₁,fix,one_mul]
  · rintro ⟨b,hb,db⟩
    refine ⟨b ∘ e,(IsLocallyConstant.iff_eventually_eq _).mp (hb.comp_continuous e.continuous),
      funext₂ fun g h => ?_⟩
    have d' := congrFun (congrFun db (e g)) (e h)
    change b (e h) - b (e g * e h) + b (e g) = z.val (e.symm (e g)) (e.symm (e h)) at d'
    rw [e.symm_apply_apply,e.symm_apply_apply] at d'
    rw [d₁,fix,one_mul,comp_apply,comp_apply,comp_apply,map_mul]
    exact d'

def classTransport : C.H2 →ₗ[k] H (trivR k U) :=
  (LinearMap.range C.cob).liftQ ((LocalCoh.cls _).comp (pushTwo e fix)) (by
    intro z hz
    exact (pushTwo_zero e C fix z).mp ((Submodule.Quotient.mk_eq_zero _).mpr hz))

def twoEquiv : C.H2 ≃ₗ[k] H (trivR k U) :=
  LinearEquiv.ofBijective (classTransport e C fix) (by
    constructor
    · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
      obtain ⟨z,rfl⟩ := C.cls_surjective x
      exact (pushTwo_zero e C fix z).mpr hx
    · intro y
      obtain ⟨u,rfl⟩ := LocalCoh.cls_surjective y
      obtain ⟨z,rfl⟩ := pushTwo_surjective e fix u
      exact ⟨C.cls z,rfl⟩)

end Transport
end ECPoints.Global.Procyclic.Defect
#print axioms ECPoints.Global.Procyclic.Defect.oneEquiv
#print axioms ECPoints.Global.Procyclic.Defect.twoEquiv
