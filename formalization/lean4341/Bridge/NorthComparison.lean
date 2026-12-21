import Bridge.NorthBasis

/-!
# What identifies a signed diagram with the ordinary Kummer conditions

Only the tests on closed cochains at nonquiet primes are additional
inputs. In particular this result makes no assertion that every
ramified twist at a nonquiet prime preserves the Kummer image.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 7300
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open ECPoints.Curve ECPoints.Local.Points
open Function Filter Topology Module
open Arithmetic (supQ)
open Selmer Primitive Bar Boundary ContinuousFibre ResidualRows
open Selmer.SwitchRing.Frame.Arithmetic
open scoped ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J]
  (C : Cyclo.Data J (ZMod p) p.val) (f : ℤ_[p] →+* J)
  (χ : Additive (GKS (supQ s)) →+ Fin p.val)

local notation "D" => tateData E p hp good
local notation "k" => ZMod p
local notation "V" => Leaf p
local notation "L" => action E p (allowed_good E p hp good)

variable (M : Prime.Marks s)
local notation "B" => signedAction E p hp good C f χ
local notation "A₀" => Prime.sites point M
local notation "U" => diagram E p (allowed_good E p hp good) M
variable (G : Diagram (Prime.sites point M) (signedAction E p hp good C f χ) (𝓝) (fun _ => 𝓝))


def KummerAt (v : s) : Prop :=
  ∀ z : placeCycles ((B).comp ((A₀).loc v)) (𝓝),
    z.val ∈ localImage (G.pos v) ↔ z.val ∈ precycles (kummerSpace E p v.val)

local notation "M₀" => KummerAt E p hp good C f χ M G

def Tests : Prop := ∀ v, ¬ Quiet E p v.val → (M₀) v

theorem local_image (v : s) (hv : (M₀) v) :
    ∀ z : placeCycles ((B).comp ((A₀).loc v)) (𝓝),
      z.val ∈ localImage (G.pos v) ↔ z.val ∈ localImage ((U).pos v) := by
  intro z
  change _ ↔ z.val ∈ localImage (positive E p _ v.val)
  rw [positive_image]
  exact hv z

theorem signed_local_half (odd : 2 < p.val) (v : s) (hv : (M₀) v) :
    finrank k (HAt (A₀) (B) (fun _ => 𝓝) v) = 2 * finrank k (positiveAt G v) := by
  let e := LinearEquiv.refl k (V)
  have act := Transport.local_action (A := (A₀)) e (signed_act E p hp good C f χ) v
  let a := Transport.classes e act (𝓝)
  let b := Transport.positives (P := G.pos v) (Q := (U).pos v) e act
    (local_image E p hp good C f χ M G v hv)
  exact a.finrank_eq.trans ((diagram_half E p _ M odd v).trans
    (congrArg (fun n : ℕ => 2 * n) b.finrank_eq.symm))

variable (odd : 2 < p.val) (tests : Tests E p hp good C f χ M G)

include odd tests in
theorem matching (v : s) : (M₀) v := by
  by_cases h : Quiet E p v.val
  · intro z
    have t : ((B).comp ((A₀).loc v)) = localRep E p v.val := signed_at E p hp good C f χ _
    have hz : z.val ∈ placeCycles (localRep E p v.val) (𝓝) := by
      rw [← t]
      exact z.property
    have := quiet_classes E p odd h
    let a : placeCycles (localRep E p v.val) (𝓝) := ⟨_,hz⟩
    have hm := (mem_precycles (kummerSpace E p v.val) a).mpr (by
      rw [Subsingleton.elim ((placeBoundaries _ _).mkQ a) 0]
      exact Submodule.zero_mem _)
    exact iff_of_true (quiet_all E p hp good C f χ odd h (G.pos v) z) hm
  exact tests v h


include odd tests in
theorem all_local (v : s) (z : placeCycles ((B).comp ((A₀).loc v)) (𝓝)) :
    z.val ∈ localImage (G.pos v) ↔ z.val ∈ localImage ((U).pos v) :=
  local_image E p hp good C f χ M G v (matching E p hp good C f χ M G odd tests v) z

include odd tests in
theorem signed_half (v : s) :
    finrank k (HAt (A₀) (B) (fun _ => 𝓝) v) = 2 * finrank k (positiveAt G v) :=
  signed_local_half E p hp good C f χ M G odd v (matching E p hp good C f χ M G odd tests v)

/-- The ordinary image of the signed diagram whenever the indicated
local tests agree. The global coefficient change is literally the identity. -/
def signed_selmer : GlobalSelmer G ≃ₗ[k] residualSel E p :=
  (Transport.selmer (LinearEquiv.refl k (V)) (signed_act E p hp good C f χ) G (U)
    (all_local E p hp good C f χ M G odd tests)).trans
      (selmerEquiv E p _ M (outside_good E p hp good))

open SAV in
def signed_archive : GlobalSelmer G ≃+ (variety E).Sel ℚ p.val :=
  (signed_selmer E p hp good C f χ M G odd tests).toAddEquiv.trans (archiveSelmer E p odd)

variable [Fintype s] [StarRing (ZMod p)] [TrivialStar (ZMod p)]

include tests in
theorem signed_cohomology (hi : (Curve.residual E p).IsIrreducible) :
    ArithDual.Cohomology G (signed_sim E p hp good C f χ)
      (Prime.globalConditions hp) (Prime.localConditions point hp) (Prime.invariant point hp odd) :=
  Prime.cohomology point hp M G (signed_sim E p hp good C f χ)
    (Prime.dual p) (Prime.dual_apply p) odd (Prime.columns_dim p)
    (fun x h => Curve.fixed_zero E p hi x ((signed_fixed_iff E p hp good C f χ x).mp h))
    (fun v => (signed_half E p hp good C f χ M G odd tests v).le)

end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.signed_archive
#print axioms ECPoints.Global.NorthBridge.signed_cohomology
