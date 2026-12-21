import Bridge.ProcyclicLinearClasses

/-!
# Additive transport for continuous cohomology

The underlying additive groups of cycles and H¹ are independent of
the chosen coefficient ring. Restricting the action to integers lets
us reuse the linear transport and then recover the cyclotomic action
on Selmer classes from rotation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace ECPoints.RelativeTwist.Transport
open Selmer FibreSubgroup ECPoints.Global.NorthBridge

variable {R V W G : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Group G] (μ : G →* Module.End R V)

def overInt : G →* Module.End ℤ V where
  toFun g := (μ g).toAddMonoidHom.toIntLinearMap
  map_one' := LinearMap.ext fun x => show μ 1 x = x from by rw [map_one]; rfl
  map_mul' g h := LinearMap.ext fun x =>
    show μ (g*h) x = μ g (μ h x) from by rw [map_mul]; rfl

variable (ν : G →* Module.End ℤ W) (e : V ≃+ W)
  (h : ∀ g x, e (μ g x) = ν g (e x)) (N : G → Filter G)

def cocycles : cycles μ N ≃+ cycles ν N :=
  (LinearClasses.cocycles (μ := overInt μ) (ν := ν)
    e.toIntLinearEquiv h N).toAddEquiv

def classes : H1 μ N ≃+ H1 ν N :=
  (LinearClasses.classes (μ := overInt μ) (ν := ν)
    e.toIntLinearEquiv h N).toAddEquiv

theorem cocycles_apply (z : cycles μ N) (g : G) :
    (cocycles μ ν e h N z).val g = e (z.val g) := rfl

theorem classes_mk (z : cycles μ N) :
    classes μ ν e h N ((boundaries μ N).mkQ z) =
      (boundaries ν N).mkQ (cocycles μ ν e h N z) := rfl

section Subgroup
variable (U : AddSubgroup V) (T : AddSubgroup W)

theorem map_eq (test : ∀ x, x ∈ U ↔ e x ∈ T) : U.map e.toAddMonoidHom = T := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  constructor
  · rintro ⟨z,hz,he⟩
    exact (test x).mp (e.injective he ▸ hz)
  · exact fun hx => ⟨x,(test x).mpr hx,rfl⟩

def subgroup (test : ∀ x, x ∈ U ↔ e x ∈ T) : U ≃+ T :=
  (e.addSubgroupMap U).trans (AddEquiv.addSubgroupCongr (map_eq e U T test))

theorem subgroup_apply (test : ∀ x, x ∈ U ↔ e x ∈ T) (x : U) :
    (subgroup e U T test x).val = e x.val := rfl

end Subgroup
end ECPoints.RelativeTwist.Transport

#print axioms ECPoints.RelativeTwist.Transport.classes
#print axioms ECPoints.RelativeTwist.Transport.subgroup
