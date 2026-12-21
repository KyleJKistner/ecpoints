import Bridge.PrimeMarkedFrame
import Bridge.PrimeMarkedJoint

/-!
# Old columns over a nilpotent coefficient algebra

The transition, its kernel, all local charts and the continuous pairing
data are built from the scalar reduction and the fixed-place action.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 520000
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

open Selmer.LocalQuotient Selmer.ActionSwitch
open Selmer.KummerAction Selmer.OldPrimes
open ECPoints.Curve ECPoints.Global.NorthBridge
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open scoped ECPoints.Tate

namespace Prefix
open Selmer.ProjectiveTables Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix
variable {p : Nat.Primes} {R : Type} [CommRing R] [Algebra (ZMod p) R]
  (σ : R →ₐ[ZMod p] ZMod p) {n : ℕ} (nil : RingHom.ker σ.toRingHom ^ n = ⊥)

include nil in
theorem units (a : R) (ha : σ a ≠ 0) : IsUnit a := by
  let b := algebraMap (ZMod p) R (σ a)⁻¹
  have hu : 1 - a * b ∈ RingHom.ker σ.toRingHom :=
    RingHom.mem_ker.mpr (show σ (1 - a * b) = 0 by
      rw [map_sub,map_one,map_mul,show σ b = (σ a)⁻¹ from σ.commutes _,mul_inv_cancel₀ ha,sub_self])
  have h : IsNilpotent (1 - a * b) :=
    ⟨n, Ideal.mem_bot.mp (nil ▸ Ideal.pow_mem_pow hu n)⟩
  exact isUnit_of_mul_isUnit_left (show IsUnit (a * b) by simpa using h.isUnit_one_sub)

abbrev reduce : (Two → R) →+ Leaf p := (mapVector σ.toRingHom).toAddMonoidHom

lemma back (x : Leaf p) : reduce σ (Read.inc (ZMod p) R x) = x :=
  funext fun i => σ.commutes (x i)

lemma kernel [Finite R] (x : Two → R) (h : reduce σ x = 0) :
    x ∈ RingHom.ker σ.toRingHom • (⊤ : Submodule R (Two → R)) := by
  apply (ProjectiveTables.fun_mem _ x).mpr
  intro i
  have hi : x i ∈ RingHom.ker σ.toRingHom := RingHom.mem_ker.mpr (congrFun h i)
  simpa using Submodule.smul_mem_smul hi
    (Submodule.mem_top : (1 : R) ∈ (⊤ : Submodule R R))

variable {s : Set Nat.Primes} (hp : p ∈ s) [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  [StarRing R]
  {α : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  {β : GKS (supQ s) →* Module.End R (Two → R)}
  (act : ∀ g x, reduce σ (β g x) = α g (reduce σ x))
  (e : Embeddings) (M : Marks s) (G : Diagram (sites e M) α (𝓝) (fun _ => 𝓝))
  (hc : LC₁ (𝓝) β) (fix : Constants.Fixed G (Read.inc (ZMod p) R) β)
  (short : Constants.Short G (form (ZMod p)) (character hp))

abbrev line (hp : p ∈ s) (R : Type) [CommRing R] [Algebra (ZMod p) R] :=
  (algebraMap (ZMod p) R).toMonoidHom.comp (character hp)

def transition :
    Chart.Transition (reduce σ) (form R) (line hp R) (form (ZMod p)) (character hp) β α where
  ρ := σ.toRingHom
  surj := fun a => ⟨_,σ.commutes a⟩
  onto := fun a => ⟨_,back σ a⟩
  smul := (mapVector σ.toRingHom).map_smulₛₗ
  act := act
  pair x y := by
    change σ (x 0 * star (y 1) - x 1 * star (y 0)) =
      σ (x 0) * star (σ (y 1)) - σ (x 1) * star (σ (y 0))
    rw [map_sub,map_mul,map_mul,JetRing.residue_star σ nil star_scalar,
      JetRing.residue_star σ nil star_scalar,star_trivial,star_trivial]
  char g := σ.commutes (character hp g)

local notation "C" => Constants.diagram G (Read.inc (ZMod p) R) hc fix

def charts [Finite R] :
    Chart.Family (reduce σ) (RingHom.ker σ.toRingHom) (form R) (line hp R)
      (form (ZMod p)) (character hp) (C) G :=
  Constants.family G (Read.inc (ZMod p) R) hc fix (algebraMap (ZMod p) R)
    (mapVector (algebraMap (ZMod p) R)).map_smulₛₗ (Read.frame_pair p)
    (fun _ => rfl) (transition σ nil hp act) (back σ) nil short

variable (sim : ∀ g x y, (form R).pair (β g x) (β g y) =
    algebraMap (ZMod p) R (character hp g) * (form R).pair x y)

include σ nil act short sim in
theorem data [Finite R] : OldContinuous.Data (C) (form R) (line hp R) :=
  origin_data e M hp (C) (fun _ => rfl) sim fun v =>
    (charts σ nil hp act e M G hc fix short v).good

end Prefix
end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.Prefix.units
#print axioms ECPoints.Global.Prime.Excision.Prefix.kernel
#print axioms ECPoints.Global.Prime.Excision.Prefix.transition
#print axioms ECPoints.Global.Prime.Excision.Prefix.charts
#print axioms ECPoints.Global.Prime.Excision.Prefix.data
