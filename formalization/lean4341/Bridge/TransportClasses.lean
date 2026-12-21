import Selmer.RowsPlaces
import Selmer.ResidualSelmerEquiv

/-!
# Continuous H¹ under equivariant change of basis

The local complexes may differ in degree zero or in higher terms.
To compare the positive images in H¹ it suffices that the local tests
agree on continuous cocycles modulo principal cochains.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 5700

namespace ECPoints.Global.Transport
open Function Filter Module
open Selmer Primitive Bar Boundary ContinuousFibre ResidualRows

variable {k V W Γ : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Group Γ]
    {μ : Γ →* Module.End k V} {ν : Γ →* Module.End k W}
    (f : V ≃ₗ[k] W) (act : ∀ g x, f (μ g x) = ν g (f x))
    (N : Γ → Filter Γ)


theorem map_eq {U : Submodule k V} {T : Submodule k W}
    (h : ∀ x, x ∈ U ↔ f x ∈ T) : U.map f.toLinearMap = T := by
  ext y
  exact ⟨fun ⟨x,hx,e⟩ => e ▸ (h x).mp hx,fun hy => by
    obtain ⟨x,rfl⟩ := f.surjective y
    exact ⟨x,(h x).mpr hy,rfl⟩⟩

def functions (X : Type*) : (X → V) ≃ₗ[k] (X → W) :=
  LinearEquiv.piCongrRight (fun _ => f)

include act in
theorem principal (v : V) :
    f ∘ d0 μ v = d0 ν (f v) := by
  funext g
  simp only [comp_apply,d0,map_sub,act]

include act in
theorem principal_iff (a : Γ → V) :
    (∃ v, a = d0 μ v) ↔ ∃ w, f ∘ a = d0 ν w := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,principal f act v⟩
  · rintro ⟨w,h⟩
    obtain ⟨v,rfl⟩ := f.surjective w
    refine ⟨v,funext fun g => f.injective ?_⟩
    exact congrFun (h.trans (principal f act v).symm) g

include act in
theorem cocycle (a : Γ → V) (g h : Γ) :
    f (d1 μ a g h) = d1 ν (f ∘ a) g h := by
  simp only [d1,map_add,map_sub,act,comp_apply]


include act in
theorem cycles_iff (a : Γ → V) :
    a ∈ placeCycles μ N ↔ f ∘ a ∈ placeCycles ν N := by
  constructor
  · rintro ⟨lc,da⟩
    refine ⟨fun g => (lc g).mono (fun h e => congrArg f e),?_⟩
    funext g h
    rw [← cocycle f act,da,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,map_zero]
  · rintro ⟨lc,da⟩
    refine ⟨fun g => (lc g).mono (fun h e => f.injective e),?_⟩
    funext g h
    apply f.injective
    rw [cocycle f act,da,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,map_zero]

def cycles : placeCycles μ N ≃ₗ[k] placeCycles ν N :=
  (functions f Γ).ofSubmodules _ _ (map_eq _ (cycles_iff f act N))

def classes : PlaceH1 μ N ≃ₗ[k] PlaceH1 ν N :=
  Submodule.Quotient.equiv _ _ (cycles f act N)
    (map_eq _ (fun z => principal_iff f act z.val))

theorem classes_mk (z : placeCycles μ N) :
    classes f act N ((placeBoundaries μ N).mkQ z) =
    (placeBoundaries ν N).mkQ (cycles f act N z) := rfl

variable {N}

theorem positive_iff (P : Positive μ N) (z : placeCycles μ N) :
    z.val ∈ localImage P ↔ (placeBoundaries μ N).mkQ z ∈ placeImage μ N P.u1 := by
  have h := ResidualSelmerEquiv.localImage_iff P (show FibreSubgroup.cycles μ N from z)
  rw [FibreSubgroup.mem_positiveImage] at h
  refine h.trans ?_
  constructor
  · rintro ⟨a,ha,w,hw⟩
    exact ⟨a,ha,Eq.symm ((Submodule.Quotient.eq _).mpr ⟨w,hw.symm⟩)⟩
  · rintro ⟨a,ha,e⟩
    obtain ⟨w,hw⟩ := (Submodule.Quotient.eq (placeBoundaries μ N)).mp e.symm
    exact ⟨a,ha,w,hw.symm⟩

variable {P : Positive μ N} {Q : Positive ν N}
    (images : ∀ z : placeCycles μ N, z.val ∈ localImage P ↔ f ∘ z.val ∈ localImage Q)

include images act in
theorem positive_map :
    (placeImage μ N P.u1).map (classes f act N).toLinearMap = placeImage ν N Q.u1 := by
  apply map_eq
  intro a
  obtain ⟨z,rfl⟩ := (placeBoundaries μ N).mkQ_surjective a
  rw [classes_mk,← positive_iff,← positive_iff]
  exact images z

def positives : placeImage μ N P.u1 ≃ₗ[k] placeImage ν N Q.u1 :=
  (classes f act N).ofSubmodules _ _ (positive_map f act images)

end ECPoints.Global.Transport

#print axioms ECPoints.Global.Transport.classes
#print axioms ECPoints.Global.Transport.positives
