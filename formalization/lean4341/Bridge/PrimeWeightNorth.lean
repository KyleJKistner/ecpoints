import Bridge.PrimeWeightRecord
import Bridge.PrimeMarkedDirection

/-!
# The actual two amplitudes at canonical North sites

The parameter e encodes the two nonzero weights only. Changing the
finite generators realizes both independently while preserving all
absolute local maps and the trace at the original North embedding.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}


open ECPoints.Global.NorthBridge Selmer.KummerAction
open Selmer.CochainLift Selmer.ActionSwitch
variable {Γ F : Type} [Field F] [Group Γ]
  {π : GKS (supQ s) →* Γ} {D : Roots (ZMod p) F} {L : Γ →* (F →+* F)}

open NumberField
namespace FieldModel
variable {q : Nat.Primes}

variable {M : Marks s} {old : Finset s}

open Additive
open scoped Fin.CommRing


def weights (p : Nat.Primes) (e : Embeddings) (v : s) : (ZMod p)ˣ :=
  -amplitude p e v.val

theorem scale_char (e : Embeddings) (v : s) (h : p.val ∣ v.val.val - 1)
    (g : GKS (supQ s)) :
    (weights p e v).val * ZMod.finEquiv p
      (Mark.etaAt h (amplitude p point v.val) v.property (.ofMul g)) =
      ZMod.finEquiv p (Mark.etaAt h (amplitude p e v.val) v.property (.ofMul g)) := by
  obtain ⟨u,rfl⟩ := π_surjective s g
  rw [Mark.etaAt_π,Mark.etaAt_π,Mark.eta_value,Mark.eta_value,weights,amplitude_point]
  simp

namespace Packet
variable (P : Packet π p M old) (e : Embeddings) [Finite Γ]

abbrev canonical := sources p point M π P.onto P.lc

def frame : Weight.Frame (LocalQuotient.sites (quotientSites point M π) (P.canonical.source)) p := by
  let : ∀ v, Finite ((quotientSites point M π).D v) := fun v =>
    inferInstanceAs (Finite (decomposition point π v))
  let : ∀ v, Finite ((LocalQuotient.sites (quotientSites point M π) P.canonical.source).D v) :=
    LocalQuotient.finite_sites _ _
  exact Weight.Frame.choose _ (weights p e)

theorem scale_left (g : GKS (supQ s)) :
    (weights p e M.q₀).val * (P.marks point).left.ψ (π g) =
      ZMod.finEquiv p (P.leftChar e (ofMul g)) := by
  rw [P.left_char]
  exact scale_char e M.q₀ (P.split _ (Or.inr (Or.inl rfl))) g

theorem scale_right (g : GKS (supQ s)) :
    (weights p e M.q₁).val * (P.marks point).right.ψ (π g) =
      ZMod.finEquiv p (P.rightChar e (ofMul g)) := by
  rw [P.right_char]
  exact scale_char e M.q₁ (P.split _ (Or.inr (Or.inr rfl))) g

theorem matched (fix : ∀ v : s, v ∉ old → v ≠ M.q₀ → v ≠ M.q₁ →
      P.delta e (ofMul (loc point s v.val (North.frob v.val))) = 0) :
    Weight.Fixed P.canonical (P.marks point) (P.frame e) := by
  intro v hv h₀ h₁ a
  obtain ⟨g,hg⟩ := a.property
  change π (loc point s v.val g) = a.val at hg
  change (weights p e M.q₁).val * (P.marks point).right.ψ a.val =
    (weights p e M.q₀).val * (P.marks point).left.ψ a.val
  rw [← hg,P.scale_right,P.scale_left,← character_loc e s v.val (P.rightChar e),
    ← character_loc e s v.val (P.leftChar e),← P.right_char,← P.left_char]
  exact (P.marks e).fixed_of_match (P.matching e fix) v hv h₀ h₁ (decompositionMap e π v g)

variable (R : Type*) [CommRing R] [Algebra (ZMod p) R]

abbrev weighted := Weight.dir P.canonical (P.marks point) (P.frame e) R

theorem weighted_slope (g : GKS (supQ s)) :
    (P.weighted e R).ψ (π g) = ((P.delta e (ofMul g)).val : R) := by
  change algebraMap (ZMod p) R ((weights p e M.q₁).val * (P.marks point).right.ψ (π g) -
    (weights p e M.q₀).val * (P.marks point).left.ψ (π g)) = _
  rw [P.scale_left,P.scale_right,← map_sub]
  let u := P.delta e (ofMul g)
  change algebraMap (ZMod p) R (ZMod.finEquiv p u) = (u.val : R)
  have he := map_natCast (ZMod.finEquiv p) u.val
  rw [Fin.cast_val_eq_self] at he
  rw [he,map_natCast]

end Packet
end FieldModel
end ECPoints.Global.Prime.Excision.Marked
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.matched
#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Packet.weighted_slope
