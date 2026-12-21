import Selmer.FibreSubgroup

/-!
# Change of coefficients for continuous H¹ over a commutative ring

An equivariant linear equivalence acts directly on cocycles. This is
the commutative-ring version of the field comparison in TransportClasses,
for the cohomology quotient used by AllPlaces.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

namespace ECPoints.Global.NorthBridge.LinearClasses
open Selmer Primitive Bar FibreSubgroup Function

variable {R V W G : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [Group G] {μ : G →* Module.End R V}
  {ν : G →* Module.End R W}
  (f : V ≃ₗ[R] W) (act : ∀ g x, f (μ g x) = ν g (f x)) (N : G → Filter G)

theorem map_eq {U : Submodule R V} {T : Submodule R W}
    (h : ∀ x, x ∈ U ↔ f x ∈ T) : U.map f.toLinearMap = T := by
  ext y
  obtain ⟨x,rfl⟩ := f.surjective y
  constructor
  · rintro ⟨z,hz,e⟩
    exact (h x).mp (f.injective e ▸ hz)
  · exact fun hx => ⟨x,(h x).mpr hx,rfl⟩

include act in
theorem congr_d (a : G → V) (g h : G) :
    f (d1 μ a g h) = d1 ν (f ∘ a) g h := by
  simp only [d1,map_add,map_sub,act,comp_apply]

include act in
theorem cycles_iff (a : G → V) : a ∈ cycles μ N ↔ f ∘ a ∈ cycles ν N := by
  constructor
  · rintro ⟨lc,da⟩
    refine ⟨fun g => (lc g).mono (fun _ e => congrArg f e),?_⟩
    change d1 μ a = 0 at da
    change d1 ν (f ∘ a) = 0
    funext g h
    rw [← congr_d f act,da,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,map_zero]
  · rintro ⟨lc,da⟩
    refine ⟨fun g => (lc g).mono (fun _ e => f.injective e),?_⟩
    change d1 ν (f ∘ a) = 0 at da
    change d1 μ a = 0
    funext g h
    apply f.injective
    rw [congr_d f act,da,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,map_zero]

noncomputable def cocycles : cycles μ N ≃ₗ[R] cycles ν N :=
  let e := LinearEquiv.piCongrRight (fun _ : G => f)
  e.ofSubmodules _ _ (map_eq e (cycles_iff f act N))


include act in
theorem congr_d0 (x : V) (g : G) : f (d0 μ x g) = d0 ν (f x) g := by
  simp only [d0,map_sub,act]

theorem boundaries_iff (z : cycles μ N) :
    z ∈ boundaries μ N ↔ cocycles f act N z ∈ boundaries ν N := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨f x,funext fun g => (congr_d0 f act x g).symm.trans (congrArg f (congrFun hx g))⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := f.surjective y
    exact ⟨x,funext fun g => f.injective ((congr_d0 f act x g).trans (congrFun hy g))⟩

noncomputable def classes : H1 μ N ≃ₗ[R] H1 ν N :=
  Submodule.Quotient.equiv _ _ (cocycles f act N)
    (map_eq _ (boundaries_iff f act N))

theorem classes_mk (z : cycles μ N) :
    classes f act N ((boundaries μ N).mkQ z) =
      (boundaries ν N).mkQ (cocycles f act N z) := rfl

end ECPoints.Global.NorthBridge.LinearClasses

#print axioms ECPoints.Global.NorthBridge.LinearClasses.classes
#print axioms ECPoints.Global.NorthBridge.LinearClasses.classes_mk
