import Bridge.RestrictionSplit
import Bridge.LocalDimension

/-!
# Global cohomology on a summand with vanishing H⁰

Recover Selmer.ArithDual.Cohomology directly using a larger balanced
representation. Neither the global Euler formula for the summand nor
duality inputs for the complementary coefficient module are required.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

namespace ECPoints.Global
open OAI.NumberTheory.Transcendence Modularity.Def Modularity.Def.LocalEP
open Selmer Primitive Boundary ResidualRows ContinuousFibre ContinuousTail
  ScalarRealization ScalarRealization.Compact Subcomplex ArithDual
open Function Module Representation
open scoped Topology
attribute [local instance] factInterp

/-- Two splittings adjoint under the pairings. -/
structure Retract {k Γ V W : Type} [Group Γ] [Field k] [StarRing k]
    [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (μ : Representation k Γ V) (ν : Representation k Γ W)
    (f : Translation.Form k V) (F : Translation.Form k W) where
  i : IntertwiningMap μ ν
  r : IntertwiningMap ν μ
  a : IntertwiningMap ν μ
  j : IntertwiningMap μ ν
  ri : ∀ x, r (i x) = x
  aj : ∀ x, a (j x) = x
  ia : ∀ x y, F.pair (i x) y = f.pair x (a y)
  rj : ∀ x y, f.pair (r x) y = F.pair x (j y)

variable {p : Nat.Primes} {Γ V W S : Type} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [Fintype S] [Nonempty S]
  [AddCommGroup V] [Module (ZMod p) V] [Finite V]
  [AddCommGroup W] [Module (ZMod p) W] [Finite W]
  {A : Sites Γ S} [∀ v, TopologicalSpace (A.D v)] [∀ v, IsTopologicalGroup (A.D v)]
  {μ : Representation (ZMod p) Γ V} {ν : Representation (ZMod p) Γ W}
  {χ : Γ →* ZMod p}
  (G : Diagram A μ (𝓝) (fun _ => 𝓝)) (J : Diagram A ν (𝓝) (fun _ => 𝓝))
  (q : S → Nat.Primes) (b : ∀ v, Local.FieldBase p (q v) (A.D v))
  (agree : ∀ v g, χ (A.loc v g) = ((b v).w g).val)
  [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {f : Translation.Form (ZMod p) V} {F : Translation.Form (ZMod p) W}
  (s : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
  (t : ∀ g x y, F.pair (ν g x) (ν g y) = χ g * F.pair x y)
  (B : V ≃ₗ[ZMod p] Module.Dual (ZMod p) V) (pair : ∀ x y, B x y = f.pair x y)
  (C : W ≃ₗ[ZMod p] Module.Dual (ZMod p) W) (bigPair : ∀ x y, C x y = F.pair x y)
  (H : Conditions χ (𝓝)) (K : ∀ v, Conditions (χ.comp (A.loc v)) (𝓝))
  (I : ∀ v, (K v).H2 →ₗ[ZMod p] ZMod p)
  (recip : ∀ a : H.H2, ∑ v, I v (ScalarRealization.res (A.loc v) H (K v) (G.loc v) a) = 0)
  {w : Γ →* (ZMod p)ˣ} (counts : ScalarCounts p w)
  (ex : ScalarRealization.Compact.Exact H K G.loc I)
  (hi : ∀ v, Injective (I v))
  (deg : ∑ v, (b v).deg = 1)
  (zero : ∀ v, D (b v).deg (ν.comp (A.loc v)) = 0)
  (pt : Injective (compactCup J t))
  (bal : defect ν = 0)
local notation "k" => ZMod p

include agree pair bigPair recip ex hi counts deg zero pt bal in
theorem cohomology_of_retract (P : Retract μ ν f F)
    (silent : ∀ x, (∀ g, μ g x = x) → x = 0)
    (dims : ∀ v, finrank k (HAt A μ (fun _ => 𝓝) v) ≤ 2 * finrank k (positiveAt G v)) :
    Cohomology G s H K I := by
  obtain ⟨perf,image,_⟩ := perfect_of_balance J q b agree C t bigPair H K I recip
    counts ex hi deg zero pt bal
  have small := Split.bijective G J s t P.i P.r P.a P.j P.ri P.aj P.ia P.rj perf
  have onto := Split.onto_of_equations G J K I (fun v => LocalCup.ofField (b v))
    agree C (pair_sim C t bigPair) P.i P.r P.ri
    (Split.orthogonal C P.i P.a P.ia bigPair silent) image
  refine {
    glcd := counts.cd
    loccd := fun v => (b v).cd
    reciprocal := recip
    exactness := ex
    invariant := hi
    tate := site_tate G q b agree B s pair K
    pt := small
    restriction := onto
    finite := fun v => ?_
    dims := dims }
  have := (site_finite G q b v).1
  infer_instance

end ECPoints.Global

#print axioms ECPoints.Global.cohomology_of_retract
