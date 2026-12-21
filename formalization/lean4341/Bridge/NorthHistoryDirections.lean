import Bridge.PrimeHistoryBound
import Bridge.NorthHistoryWindow

/-!
# Factoring the old action through the selected directions

Each old character only needs to agree on the absolute group.
The old twist action and scalar are then determined by the residual
plane together with this exact list of directions.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6500
namespace ECPoints.Global.NorthBridge.SwitchInput
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre
open ECPoints.Curve ECPoints.Global.NorthBridge Selmer.ResidualRows
open Selmer.Frobenius DualNumber TrivSqZeroExt
open scoped Selmer.Pairing ECPoints.Tate

open Selmer.ProjectiveTables ScalarRealization.Compact
attribute [local instance] JetRing.finite TraceExtension.dual_finite



open ECPoints.Global.Prime Selmer.SwitchRing.Frame.Arithmetic Signed
open Selmer.SwitchRing Selmer.SwitchRing.Frame Normalize Matrix
attribute [local instance] jet_free jet_finite

open ECPoints.Global.Prime.Excision

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {ι : Type} (D : SwitchInput E p ι)

  [Fintype ι] {s : Set Nat.Primes}
  {R : Type} [CommRing R]
  (u : ι → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)

open Additive


variable (T : Set ι) (off : ∀ i, i ∉ T → (u i).fst = 0)
  (supp : Supported E p D u s)
  (ψ : T → Additive (GKS (supQ s)) →+ Fin p.val)
  (pass : ∀ i : T, ∀ g : North.GQ,
    ψ i (ofMul (π s g)) = D.ψ i.val (ofMul (π D.s g)))

include off pass in
theorem weight_old (g h : GKS (supQ s))
    (same : ∀ i, ψ i (ofMul g) = ψ i (ofMul h)) :
    characterOn E p D u sq ch supp g = characterOn E p D u sq ch supp h := by
  obtain ⟨a,rfl⟩ := π_surjective s g
  obtain ⟨b,rfl⟩ := π_surjective s h
  rw [characterOn,factor_π,factor_π]
  change weight p u sq ch (ν D.ψ (π D.s a)) = weight p u sq ch (ν D.ψ (π D.s b))
  rw [weight,prefix_apply,prefix_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ T
  · let j : T := ⟨i,hi⟩
    have he : D.ψ i (ofMul (π D.s a)) = D.ψ i (ofMul (π D.s b)) :=
      (pass j a).symm.trans ((same j).trans (pass j b))
    have hx : (ν D.ψ (π D.s a)).toAdd i = (ν D.ψ (π D.s b)).toAdd i :=
      congrArg Neg.neg he
    rw [hx]
  rw [off i hi,smul_zero,smul_zero]

namespace Position
variable {E p D} {j : ι} {e : Embeddings} (P : Position D j e)
  [StarRing R] [Algebra (ZMod p) R] [DecidableEq ι]
  (K : Coef.Model p.val p.val)
  (σ : R →ₐ[ZMod p] ZMod p)
  (neg : ∀ i, star (u i).fst = -(u i).fst)
  (ok : Supported E p D u P.S.earlier)
  (χ : T → Additive (GKS (supQ P.S.earlier)) →+ Fin p.val)

local notation "B" => action P σ u sq ch neg ok K

def directions (off : ∀ i, i ∉ T → (u i).fst = 0)
    (lc : ∀ i, LC₁ (𝓝) (fun g => χ i (ofMul g)))
    (hχ : ∀ i : T, ∀ g : North.GQ,
      χ i (ofMul (π P.S.earlier g)) = D.ψ i.val (ofMul (π D.s g))) :
    Prefix.Action.Directions (B) T where
  ψ := χ
  lc := lc
  det g := action_det E p (allowed_good E p P.S.hp
    (kept_good E p D (earlier_kept E p D P.i P.kept P.M P.S P.quiet))) P.S.hp g
  acts := by
    intro g h he
    have hα := History.head_action (B).α χ he
    have hθ := weight_old E p D u sq ch T off ok χ hχ g h
      (History.head_characters (B).α χ he)
    apply LinearMap.ext
    intro x
    let θ := characterOn E p D u sq ch ok
    change Prefix.extend (B).α θ g x = Prefix.extend (B).α θ h x
    change θ g = θ h at hθ
    rw [Prefix.apply,Prefix.apply,hα,hθ]

end Position
end ECPoints.Global.NorthBridge.SwitchInput
#print axioms ECPoints.Global.NorthBridge.SwitchInput.weight_old

#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.directions
