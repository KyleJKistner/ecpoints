import Bridge.FlagDual

/-!
# Compact separation at finite arithmetic sites

Discharge the local hypotheses of the two-step filtration argument
using actual two-prime local duality, independently of global scalar
cohomological dimension and scalar localization exactness.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8300

namespace ECPoints.Global.Flag
open Selmer Primitive Boundary Bar ResidualRows ContinuousFibre ContinuousTail ArithDual
open ScalarRealization ScalarRealization.Compact Subcomplex
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.Transcendence.Modularity.Def.LocalEP (SES)
open Function Module Representation
open scoped Topology
attribute [local instance] factInterp

variable {p : Nat.Primes} {Γ V W S : Type} [Group Γ] [TopologicalSpace Γ] [Fintype S]
  [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  [AddCommGroup W] [Module (ZMod p) W] [Finite W]
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)] [∀ v, IsTopologicalGroup (A.D v)]
  {μ : Representation (ZMod p) Γ V} {ν : Representation (ZMod p) Γ W}
  {χ : Γ →* ZMod p}
  (G : Diagram A μ (𝓝) (fun _ => 𝓝)) (J : Diagram A ν (𝓝) (fun _ => 𝓝))
  (ℓ : S → Nat.Primes) (b : ∀ v, Local.FieldBase p (ℓ v) (A.D v))
  (agree : ∀ v g, χ (A.loc v g) = ((b v).w g).val)
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (symm : ∀ x y, B x y = B y x)
  (sim : ∀ g x y, B (μ g x) (μ g y) = χ g * B x y)
  {F : Translation.Form (ZMod p) W}
  (s : ∀ g x y, F.pair (ν g x) (ν g y) = χ g * F.pair x y)
  (C : W ≃ₗ[ZMod p] Module.Dual (ZMod p) W) (pair : ∀ x y, C x y = F.pair x y)
  (H : Conditions χ (𝓝)) (K : ∀ v, Conditions (χ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)
  (hi : ∀ v, Injective (I v))
  (i : IntertwiningMap μ ν) (q : IntertwiningMap ν μ)
  (adj : ∀ x y, F.pair (i x) y = B x (q y))
local notation "k" => ZMod p

omit [Finite V] in
include agree hi pair in
theorem tate : Injective (localAdjoint J.action
    (Data.ofLocal A H K G.loc I recip).base_descends s) := by
  let σ := Data.ofLocal A H K G.loc I recip
  have dual := site_tate J ℓ b agree C s pair K
  exact (adjoint_injective_iff J.action σ.base_descends s).mpr
    (nondegenerate_of_places F σ (placeDual H s J K I recip hi dual))

include agree hi symm adj pair sim in
theorem trace_at_sites (ses : SES i q) (small : Ordinary G) :
    Injective (traced J (Data.ofLocal A H K G.loc I recip).base_descends s) := by
  have : ∀ v, Finite (HAt A μ (fun _ => 𝓝) v) := fun v => (site_finite G ℓ b v).1
  have : ∀ v, FiniteDimensional k (HAt A μ (fun _ => 𝓝) v) :=
    fun _ => by infer_instance
  have : FiniteDimensional k (LocalH1 A μ (fun _ => 𝓝)) := finite_of_places A μ (fun _ => 𝓝)
  exact trace_injective G J B symm sim s (Data.ofLocal A H K G.loc I recip).base_descends
    i q adj ses small
    (tate G (Hyper.doubled G) ℓ b agree (Hyper.scale B sim)
      (Hyper.perfect B) (Hyper.agrees B) H K I recip hi)
    (tate G J ℓ b agree s C pair H K I recip hi)

include agree hi symm adj pair sim recip in
theorem raw_at_sites (ses : SES i q) (small : Ordinary G) :
    Injective (compactCup J s) := by
  intro x y h
  apply trace_at_sites G J ℓ b agree B symm sim s C pair H K I recip hi i q adj ses small
  exact LinearMap.ext fun z => congrArg
    (traceClass (Data.ofLocal A H K G.loc I recip).base_descends)
    (LinearMap.congr_fun h z)

end ECPoints.Global.Flag

#print axioms ECPoints.Global.Flag.trace_at_sites
#print axioms ECPoints.Global.Flag.raw_at_sites
