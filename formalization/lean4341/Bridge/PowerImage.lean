import Bridge.SupportPolar

/-!
# The orthogonal complement of the image of the global cocycles

A left-injective compact adjoint suffices. The proof uses ordinary
degree-one cocycles and the sum of the specified local invariants.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace ECPoints.Global.Polar
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ArithDual
open ScalarRealization ScalarRealization.Compact
open Function Module
open scoped Topology

variable {k V Γ S : Type} [Field k] [AddCommGroup V] [Module k V]
  [Group Γ] [TopologicalSpace Γ] [Fintype S]
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)]
  [StarRing k] [TrivialStar k] {f : Translation.Form k V}
  {ξ : Γ →* k} {μ : Representation k Γ V}
  (G : Diagram A μ (𝓝) (fun _ => 𝓝))
  (sim : ∀ g x y, f.pair (μ g x) (μ g y) = ξ g * f.pair x y)
  (H : Conditions ξ (𝓝)) (K : ∀ v, Conditions (ξ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[k] k)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)
local notation "T" => Data.ofLocal A H K G.loc I recip
local notation "O" => fun _ => 𝓝
local notation "P" => Support.atPair G sim K I

omit [Fintype S] [StarRing k] [TrivialStar k] in
def allLoc : placeCycles μ (𝓝) →ₗ[k] (∀ v, HAt A μ (O) v) where
  toFun y := collect A μ (O) (restricted G y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include recip in
theorem attainable (hi : Injective (traced G (T).base_descends sim))
    (x : ∀ v, HAt A μ (O) v) :
    x ∈ LinearMap.range (allLoc G) ↔
      ∀ y, ∑ v, (P) v (x v) (allLoc G y v) = 0 := by
  obtain ⟨a,rfl⟩ := collect_surjective A μ (O) x
  constructor
  · rintro ⟨z,hz⟩ y
    rw [← hz]
    exact recip (H.cls (localCycle G.act sim z y))
  intro h
  have hc : compactClass G (liftLocal G a) = 0 := by
    apply hi
    rw [map_zero]
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (placeBoundaries μ (𝓝)).mkQ_surjective x
    change (T).base (table G f (liftLocal G a) y) = 0
    rw [← connecting_cup G sim (T).base_descends]
    exact (Support.as_sum G sim H K I recip (localClass A μ (O) a)
      (localClass A μ (O) (restricted G y))).trans (h y)
  obtain ⟨z,hz,dz,w,hw⟩ := (class_zero G (liftLocal G a)).mp hc
  let y : placeCycles μ (𝓝) := ⟨z,hz,dz⟩
  have e : localClass A μ (O) (restricted G y) = localClass A μ (O) a :=
    (localClass_eq A μ (O) _ _).mpr ⟨w,by
      change ResidualRows.res A z - a.val = bd A μ w
      change ResidualRows.res A z - bd A μ w = a.val at hw
      rw [← hw,sub_sub_cancel]⟩
  exact ⟨y,congrArg (localEquiv A μ (O)) e⟩

end ECPoints.Global.Polar

#print axioms ECPoints.Global.Polar.attainable
