import Bridge.OrdinaryStabilizer

/-!
# Detecting scalar characters yield independent localized classes

Evaluate a local coboundary at a point fixed by the local element.
It vanishes there, and the Shapiro representative recovers the
original character at the corresponding conjugate.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8100

namespace ECPoints.Global.PermutationTest
open OAI.NumberTheory.Transcendence Arith Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail
open Function Module Representation
open scoped Topology
attribute [local instance] factInterp

variable {Γ X S : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [MulAction Γ X] [Finite X] {U : Subgroup Γ}
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)]
  (o : Orbit U X) {p : Nat.Primes}
local notation "k" => ZMod p
local notation "μ" => scalar p Γ
local notation "ν" => permute μ X

variable (G : Diagram A (permute (scalar p Γ) X) (𝓝) (fun _ => 𝓝))

def expand : LocalCoh.Z (scalar p U) →ₗ[k] placeCycles ν (𝓝) where
  toFun z := ⟨fun g x => z.val (o.r g x),by
    rw [LocalCup.cycles_eq]
    have he : (fun g x => z.val (o.r g x)) = o.form («μ» := μ) z 0 := by
      funext g x
      simp [Orbit.form,scalar]
    rw [he]
    exact o.form_mem («μ» := μ) (IsLocallyConstant.const _) z 0⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def located : LocalCoh.Z (scalar p U) →ₗ[k] LinearMap.range (Row.locate G) :=
  (Row.locate G).rangeRestrict.comp ((placeBoundaries ν (𝓝)).mkQ.comp (expand o))

theorem eval_zero (z : LocalCoh.Z (scalar p U)) (h : located o G z = 0)
    (v : S) (x : X) (g : stab A v x) : z.val (theta A o v x g) = 0 := by
  have e := congrArg Subtype.val h
  change localClass A ν (fun _ => 𝓝) (ArithDual.restricted G (expand o z)) = 0 at e
  obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero (localBoundaries A ν (fun _ => 𝓝))).mp e
  have hh := congrFun (congrFun (congrFun hw v) g.val) x
  change z.val (theta A o v x g) = w v ((A.loc v g.val)⁻¹ • x) - w v x at hh
  rw [hh,stable,sub_self]

variable {W : Type} [AddCommGroup W] [Module (ZMod p) W]
  (F : W →ₗ[ZMod p] LocalCoh.Z (scalar p U))

theorem located_injective (detect : Detect A o F) : Injective ((located o G).comp F) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  exact detect a (eval_zero o G _ ha)

theorem located_rank [FiniteDimensional k (LocalH1 A ν (fun _ => 𝓝))]
    (detect : Detect A o F) : finrank k W ≤ finrank k (LinearMap.range (Row.locate G)) :=
  LinearMap.finrank_le_finrank_of_injective (located_injective o G F detect)

end ECPoints.Global.PermutationTest

#print axioms ECPoints.Global.PermutationTest.located_rank
