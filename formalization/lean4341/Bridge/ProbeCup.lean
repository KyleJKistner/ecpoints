import Bridge.ProbeColumns

/-!
# Application to the local cup product used by the archive

Given scalar reciprocity and the projection formula on two lists,
the local pairing is injective. Any chosen basis of a positive
subspace admits the test columns of HalfLocal, with the resulting
classes in the span of the two original lists.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
namespace ECPoints.Probe.Frame
open Selmer Primitive ResidualRows Boundary ContinuousFibre ScalarRealization
open Selmer.ArithDual Selmer.ArithDual.Audit Module
open scoped Topology

variable {G W : Type*} [Group G] [TopologicalSpace G] [AddCommGroup W]
  {p : ℕ} [Fact p.Prime] [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  [Module (ZMod p) W] {L : G →* Module.End (ZMod p) W}
  {F : Frame L} {χ : G →* ZMod p} {form : Translation.Form (ZMod p) W}
  (act : LC₁ (𝓝) L) (H : Conditions χ (𝓝))
  (sim : ∀ g x y, form.pair (L g x) (L g y) = χ g * form.pair x y)
  (I : H.H2 →ₗ[ZMod p] ZMod p)
  {e f : ZMod p × ZMod p} {ι κ : Type*}
  (joint : Function.Injective ((F.readings (𝓝) e).prod (F.readings (𝓝) f)))
  (X : Columns F (post I (localCup act H sim)) e ι)
  (Y : Columns F (post I (localCup act H sim)) f κ)

include joint X Y

theorem cup_injective : Function.Injective (localCup act H sim) := by
  intro x y h
  apply injective joint X Y
  exact LinearMap.ext fun t => congrArg I (LinearMap.congr_fun h t)

theorem cross [FiniteDimensional (ZMod p) (PlaceH1 L (𝓝))]
    (P : Positive L (𝓝)) (b : Basis (Fin (finrank (ZMod p) (Pos P))) (ZMod p) (Pos P)) :
    Cross act H sim I P b := by
  obtain ⟨t,ht⟩ := witnesses joint X Y b
  choose y hy using fun j => (placeBoundaries L (𝓝)).mkQ_surjective (t j).val
  refine ⟨y,fun i j => ?_⟩
  rw [hy]
  exact ht i j

end ECPoints.Probe.Frame
#print axioms ECPoints.Probe.Frame.cup_injective
#print axioms ECPoints.Probe.Frame.cross
