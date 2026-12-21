import Bridge.PrimeExcisionModel
import Bridge.GKSRaw
import Selmer.OldContinuousRecord

/-!
# Arithmetic primitives on the old support

The scalar localization theorem for the rational restricted Galois
group gives injectivity over the whole truncated coefficient algebra.
In particular the finite record containing both the symmetric cup
primitive and an arbitrary additional finite action exists without
postulating independent duality or abelian containment data.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre
open Selmer.ResidualRows
open Selmer.Frobenius

variable (e : Embeddings) {s t : Set Nat.Primes} (M : Marks s) (L : Marks t)
  (i : s ⊆ t)

variable {p : Nat.Primes} (hp : p ∈ s) (odd : 2 < p.val)
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {μ : GKS (supQ s) →* Module.End R V}
  (C : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝))

include odd in
theorem prime_injective : Primitive.InjectiveH₂ (OldContinuous.places C) (character hp) :=
  (ScalarRealization.injective_iff (OldContinuous.places C)
    (globalConditions hp) (localConditions e hp)).mp (trace_injective hp e M odd)

variable [Algebra (ZMod p) R] {χ : GKS (supQ s) →* R}
  (cyclo : ∀ g, χ g = algebraMap (ZMod p) R (character hp g))

include odd cyclo in
theorem old_injective [FiniteDimensional (ZMod p) R] :
    Primitive.InjectiveH₂ (OldContinuous.places C) χ :=
  (prime_injective e M hp odd C).extend (Module.finBasis (ZMod p) R).equivFun χ
    (fun g r => by rw [cyclo,Algebra.smul_def])

variable [StarRing R] {f : Translation.Form R V}

theorem star_scalar (a : ZMod p) :
    star (algebraMap (ZMod p) R a) = algebraMap (ZMod p) R a := by
  have e : algebraMap (ZMod p) R a = a.val := by
    rw [← map_natCast (algebraMap (ZMod p) R),ZMod.natCast_zmod_val]
  rw [e,star_natCast]

include cyclo in
theorem origin_data
    (sim : ∀ g x y, f.pair (μ g x) (μ g y) = χ g * f.pair x y)
    (good : ∀ v, (C.pos v).Good f (χ.comp ((sites e M).loc v))) :
    OldContinuous.Data C f χ where
  scalar g := ((globalConditions hp).lc g).mono fun _ h =>
    (cyclo _).trans ((congrArg (algebraMap (ZMod p) R) h).trans (cyclo g).symm)
  fixed g := by rw [cyclo,star_scalar]
  sim := sim
  good := good

def half (R : Type*) [CommRing R] [Algebra (ZMod p) R] : R :=
  algebraMap (ZMod p) R ((2 : ZMod p)⁻¹)

omit [StarRing R] in
include odd in
theorem half_spec : half (p := p) R + half (p := p) R = 1 := by
  unfold half
  rw [← map_add,← two_mul,mul_inv_cancel₀ (Arithmetic.two_ne_zero odd),map_one]

variable [FiniteDimensional (ZMod p) R] (D : OldContinuous.Data C f χ)
  {ι : Type*} (x : OldContinuous.Columns C ι)
  {Q : Type*} [Group Q] (τ : GKS (supQ t) →* Q)

open OldContinuous (bundle Bundle)
local notation "π₀" => project i

abbrev joint :=
  D.joint x (old_injective e M hp odd C cyclo) (half_spec (R := R) odd) (π₀) τ

theorem joint_finite [Finite R] [Finite V] [Finite Q] [Finite ι] :
    Finite (joint e M i hp odd C cyclo D x τ).Q :=
  D.finite_joint x _ _ _ _

theorem joint_lc [Fintype ι] (lc : LC₁ (𝓝) τ) :
    LC₁ (𝓝) (joint e M i hp odd C cyclo D x τ).π :=
  D.lc_joint x _ _ _ _ (fun _ => (projection_quotient (includePlaces i)).continuous.continuousAt) lc

theorem joint_symmetric :
    (joint e M i hp odd C cyclo D x τ).descend.Symmetric :=
  D.joint_symmetric _ _ _ _ _

theorem joint_table (g : GKS (supQ t)) :
    let J := joint e M i hp odd C cyclo D x τ
    J.descend.L (J.π g) = μ (project i g) ∧ J.descend.χ (J.π g) = χ (project i g) ∧
      J.descend.x (J.π g) = x.global (project i g) ∧
      J.descend.b (J.π g) =
        (D.signed x (old_injective e M hp odd C cyclo) (half_spec (R := R) odd)).b (project i g) ∧
      (J.projected (J.π g)).2 = τ g :=
  D.joint_recover _ _ _ _ _ g

end ECPoints.Global.Prime.Excision

#print axioms ECPoints.Global.Prime.Excision.old_injective
#print axioms ECPoints.Global.Prime.Excision.origin_data
#print axioms ECPoints.Global.Prime.Excision.joint_finite
#print axioms ECPoints.Global.Prime.Excision.joint_lc
#print axioms ECPoints.Global.Prime.Excision.joint_symmetric
