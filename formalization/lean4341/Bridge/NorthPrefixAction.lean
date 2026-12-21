import Bridge.NorthPrefixCharacter
import Bridge.NorthPrefixRead

/-!
# Automatic old-prefix action on the North diagram

All nonzero prefix variables are required to come from switches
supported on the earlier primes. The action on the old field is
constructed by descent of the scalar character followed by extension
of the original residual representation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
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
  {s : Set Nat.Primes} (i : s ⊆ D.s)
  (kept : ∀ v : D.s, v.val ∉ s → v ∈ D.quiet)

  (K : Coef.Model p.val p.val) [Fintype ι] [DecidableEq ι] (M : Marks s)

  (S : Prefix.Stage p M)
  (quiet : ∀ v : s, Marked.FieldModel.selected M S.prior v → old i v ∈ D.quiet)

include kept quiet in
omit [Fintype ι] [DecidableEq ι] in
theorem earlier_kept (v : D.s) (hv : v.val ∉ S.earlier) : v ∈ D.quiet := by
  by_cases h : v.val ∈ s
  · let w : s := ⟨v.val,h⟩
    apply quiet w
    by_cases hw : w ∈ S.prior
    · exact Or.inl hw
    right
    by_cases h₀ : w = M.q₀
    · exact Or.inl h₀
    exact Or.inr (by_contra fun hh => hv (S.retained w hw h₀ hh))
  exact kept v h

variable {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  (σ : R →ₐ[ZMod p] ZMod p)
  (u : ι → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  (neg : ∀ a, star (u a).fst = -(u a).fst)
  (supp : Supported E p D u S.earlier)

local notation "G" => Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet
local notation "W" => smaller E p D i kept K M
local notation "K₀" => earlier_kept E p D i kept M S quiet
local notation "α₀" => kept_action E p D (K₀)
local notation "Θ" => characterOn E p D u sq ch supp
local notation "a₀" => kept_nested E p D kept (Prefix.Stage.keep S) (K₀)

def prefixAction : Prefix.Action point S (W) σ where
  α := α₀
  proj := a₀
  β := Prefix.extend (α₀) (Θ)
  lc := Prefix.lc _ _ (restrict point S.marks M S.keep (W) (a₀)).act
    (characterOn_lc E p D u sq ch supp)
  fix v := by
    rcases active E p D K (old i (old S.keep v)) with h|h
    · left
      intro g x
      exact Prefix.unchanged (α₀) (Θ) _ (characterOn_local E p D u sq ch supp v.val g (h g)) x
    · right
      exact (Constants.restrict_silent point S.marks M S.keep (W) (a₀) v).mpr
        ((Constants.restrict_silent point M D.M i (G) (residual_project E p D i kept K)
          (old S.keep v)).mpr h)
  red := Prefix.reduction _ σ _ (characterOn_residue E p D u sq ch supp σ)
  sim := Prefix.sim (α₀) (Θ) (action_det E p _ S.hp)
    (characterOn_unitary E p D u sq ch supp neg)

private theorem asMatrix {J Λ : Type} [CommRing J] [Group Λ]
    (a : Λ →* Matrix Two Two J) (f : J →+* ZMod p) (g : Λ) :
    LinearMap.toMatrix' (Frame.action a f g) = (a g).map f := by
  have eq : Frame.action a f g = Matrix.toLin' ((a g).map f) := by
    apply LinearMap.ext
    intro x
    funext j
    change ((1 : ZMod p) • (((a g).map f) *ᵥ x)) j = (((a g).map f) *ᵥ x) j
    rw [one_smul]
  rw [eq,LinearMap.toMatrix'_toLin']

local notation "B" => prefixAction E p D i kept K M S quiet σ u sq ch neg supp
local notation "A" => Signed.matrix E p D.hp D.good K.C K.complete D.χ

private theorem nested {a b c : Set Nat.Primes} (i : a ⊆ b) (j : b ⊆ c)
    (g : GKS (supQ c)) : project i (project j g) = project (i.trans j) g := by
  obtain ⟨x,rfl⟩ := π_surjective c g
  have h₁ : project j (π c x) = π b x := π_projection j x
  have h₂ : project i (π b x) = π a x := π_projection i x
  exact (congrArg (project i) h₁).trans (h₂.trans (π_projection (i.trans j) x).symm)

omit [DecidableEq ι] in
theorem prefixAction_apply (g : GKS (supQ D.s)) (x : Two → R) :
    (B).β (project S.keep (project i g)) x = («prefix» u sq ch (ν D.ψ g)).fst •
      ((((A) g).map K.C.ρ).map (algebraMap (ZMod p) R) *ᵥ x) := by
  have he : (α₀) (project S.keep (project i g)) = Frame.action (A) K.C.ρ g :=
    ((DFunLike.congr_fun (residual_project E p D i kept K) g).trans
      (DFunLike.congr_fun (a₀) (project i g))).symm
  have hc : (Θ) (project S.keep (project i g)) = («prefix» u sq ch (ν D.ψ g)).fst := by
    rw [nested]
    exact characterOn_apply E p D u sq ch supp (S.keep.trans i) g
  change Prefix.extend (α₀) (Θ) _ _ = _
  rw [Prefix.apply,he,hc,asMatrix]

end ECPoints.Global.NorthBridge.SwitchInput
#print axioms ECPoints.Global.NorthBridge.SwitchInput.earlier_kept
#print axioms ECPoints.Global.NorthBridge.SwitchInput.prefixAction
#print axioms ECPoints.Global.NorthBridge.SwitchInput.prefixAction_apply
