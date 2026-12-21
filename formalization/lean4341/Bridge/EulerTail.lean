import Bridge.EulerRank

/-!
# Comparing the two continuous complexes in degree two

The OAI local theory uses curried functions. The Selmer archive uses
nested pairs ending in a unit. Both quotient by continuous coboundaries.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace ECPoints.Local.Tail
open OAI.NumberTheory.Transcendence.Arith.LocalCoh
open Selmer Primitive Boundary ContinuousFibre ContinuousTail ResidualSplitting
open Function Module
open scoped Topology

variable {k G V : Type} [Field k] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V] {μ : Representation k G V}
  (mul : MulCont (𝓝 : G → Filter G)) (act : LC₁ (𝓝) μ)

abbrev diff := ContinuousTail.d μ mul act
abbrev second := ordinary (diff mul act 1) (diff mul act 2)

theorem kernel (a : Co k V (𝓝 : G → Filter G) 2) :
    a ∈ LinearMap.ker (diff mul act 2) ↔ unpack2 a.val ∈ Z2 μ := by
  have h : pack2 (unpack2 a.val) = a.val := by funext ⟨g,h,⟨⟩⟩; rfl
  have e := pack_d2 μ (unpack2 a.val)
  rw [h] at e
  rw [LinearMap.mem_ker,Subtype.ext_iff]
  change bar μ 2 a.val = 0 ↔
    IsLocallyConstant (uncurry (unpack2 a.val)) ∧ ∀ g h i,
      μ g (unpack2 a.val h i) + unpack2 a.val g (h*i) =
        unpack2 a.val (g*h) i + unpack2 a.val g h
  rw [← e,and_iff_right ((LocalCup.lc_iff _).mp (unpack2_lc a.property))]
  have hh (f : G → G → G → V) : pack3 f = 0 ↔ ∀ g h i, f g h i = 0 := by
    constructor
    · intro u g h i
      exact congrFun u (g,h,i,PUnit.unit)
    · intro u
      exact funext fun t => u t.1 t.2.1 t.2.2.1
  rw [hh]
  simp only [Bar.d2,sub_add_eq_add_sub,sub_sub,sub_eq_zero]

def cycles : LinearMap.ker (diff mul act 2) ≃ₗ[k] Z2 μ where
  toFun z := ⟨unpack2 z.val.val,(kernel mul act _).mp z.property⟩
  invFun z := ⟨⟨pack2 z.val,pack2_lc ((LocalCup.lc_iff _).mpr z.property.1)⟩,(kernel mul act _).mpr z.property⟩
  left_inv z := Subtype.ext (Subtype.ext (by funext ⟨_,_,⟨⟩⟩; rfl))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cob (a : Co k V (𝓝 : G → Filter G) 1) (z : LinearMap.ker (diff mul act 2)) :
    diff mul act 1 a = z.val ↔
      OAI.NumberTheory.Transcendence.Arith.LocalCoh.d μ (ArithDual.unpack1 a) =
        (cycles mul act z).val := by
  rw [Subtype.ext_iff]
  have h (g i : G) : (diff mul act 1 a).val (g,i,PUnit.unit) =
      μ g (ArithDual.unpack1 a i) - ArithDual.unpack1 a (g*i) + ArithDual.unpack1 a g := by
    change bar μ 1 a.val (g,i,PUnit.unit) = _
    simp only [bar,internal,ArithDual.unpack1]
    abel
  constructor
  · intro e
    exact funext fun g => funext fun i => (h g i).symm.trans (congrFun e _)
  · intro e
    funext ⟨g,i,⟨⟩⟩
    exact (h g i).trans (congrFun (congrFun e g) i)

theorem kills (z : LinearMap.ker (diff mul act 2)) :
    ArithDual.cls (diff mul act 1) (diff mul act 2) z = 0 ↔
       cls μ (cycles mul act z) = 0 := by
  rw [ArithDual.cls_zero,cls_eq_zero]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨ArithDual.unpack1 a,(IsLocallyConstant.iff_eventually_eq _).mpr (ArithDual.unpack1_lc a),
      (cob mul act a z).mp h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨ArithDual.pack1 k a ((IsLocallyConstant.iff_eventually_eq _).mp ha),(cob mul act _ z).mpr h⟩

def sameKernel {X Y W : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup W]
    [Module k X] [Module k Y] [Module k W] (f : X →ₗ[k] Y) (g : X →ₗ[k] W)
    (hf : Surjective f) (hg : Surjective g) (h : ∀ x, f x = 0 ↔ g x = 0) : Y ≃ₗ[k] W :=
  (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ (Submodule.ext h)).trans (g.quotKerEquivOfSurjective hg))

def comparison : second mul act ≃ₗ[k] H μ :=
  sameKernel (k := k) (X := LinearMap.ker (diff mul act 2)) (Y := second mul act)
    (W := H μ) (ArithDual.cls (diff mul act 1) (diff mul act 2))
    ((cls μ).comp (cycles mul act).toLinearMap)
    (ArithDual.cls_surjective (diff mul act 1) (diff mul act 2))
    (by
      intro y
      obtain ⟨u,rfl⟩ := cls_surjective y
      obtain ⟨z,rfl⟩ := (cycles mul act).surjective u
      exact ⟨z,rfl⟩)
    (by exact kills mul act)

end ECPoints.Local.Tail
#print axioms ECPoints.Local.Tail.comparison
