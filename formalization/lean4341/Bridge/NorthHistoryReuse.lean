import Bridge.NorthHistoryCurrent

/-!
# A class reading for a single earlier source shared by many positions
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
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


variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {ι : Type} {d : ℕ} [Fintype ι] [DecidableEq ι]
  (D : SwitchInput E p ι) [Fintype D.s] (K : Coef.Model p.val p.val)
  (odd : 2 < p.val) {m : ℕ} (hm : 0 < m)

local notation "A" => Signed.matrix E p D.hp D.good K.C K.complete D.χ
local notation "G" => Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet
local notation "Q" => fixedDiagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet m
  D.ψ D.lcψ D.fixed
local notation "δ" => Signed.multiplier E p D.hp D.good K.C K.complete

namespace Position
variable {D K odd hm} {j : ι} {e : Embeddings} (P : Position D j e)
  {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  (σ : R →ₐ[ZMod p] ZMod p)
  (u : ι → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  (neg : ∀ a, star (u a).fst = -(u a).fst)
  (supp : Supported E p D u P.S.earlier)

variable [Finite R] [FiniteDimensional (ZMod p) R]
  {l : ℕ} (nil : RingHom.ker σ.toRingHom ^ (l+1) = ⊥)

  (α : Additive North.GQ →+ Fin p.val) (hα : Signed.absolute p D.χ = α)
  (ψ : North.GQ →* R) (hψ : rawWeight E p D u sq ch = ψ)

  (basis : Module.Basis (Fin d) (ZMod p) (tupleSel E p α))
  {Δ : Matrix (Fin d) (Fin d) (Frame.B K.C m ι)}
  (Y : Realization D K odd hm (transported E p D odd K α hα basis) Δ)

open Marked.FieldModel AbsoluteFrame

variable {s : Set Nat.Primes} (S : Source E p s α ψ)
  (x : S.Lift σ basis) (U : Finset s) (hs : s = P.S.earlier)
  (hu : U.image Subtype.val = P.S.prior.image Subtype.val)

local notation "Z" => History.difference p (S.table odd U x.x)
  (Subtype.val (Marks.q₀ (Position.M P))) (Subtype.val (Marks.q₁ (Position.M P)))
  (weights p e (Marks.q₀ (Position.M P))) (weights p e (Marks.q₁ (Position.M P)))


private theorem same_prior {s t : Set Nat.Primes} (i : s ⊆ t)
    (a : Finset s) (b : Finset t)
    (h : a.image Subtype.val = b.image Subtype.val) :
    a.map (old i) = b := by
  apply Finset.image_injective Subtype.val_injective
  rw [Finset.map_eq_image,Finset.image_image]
  exact h

include Y neg supp nil hψ hs hu in
theorem previous_iff
    (eps : u j = ε) (other : ∀ a, a ≠ j → (u a).snd = 0)
    (H : Matrix (Fin d) (Fin d) R)
    (ann : ∀ r ∈ RingHom.ker σ.toRingHom, ∀ a b, r * H a b = 0) :
    Δ.map (Read.scalarMap (K.C.residue hm) u sq ch) = Pairing.deform 0 H ↔ Z = H := by
  subst s
  have hp := same_prior P.S.keep U P.S.prior hu
  let T := source P Y σ u sq ch neg supp nil α hα ψ hψ
  let y := Source.Lift.move T x
  have hg : Given P (b := transported E p D odd K α hα basis) σ u sq ch neg supp y.x :=
    (given_iff P σ u sq ch neg supp y.x α hα basis).mpr y.reps
  have ht : history P Y σ u sq ch neg supp nil y.x U = S.table odd U x.x :=
    Source.Lift.move_table T odd U x
  rw [history_iff P Y σ u sq ch neg supp nil y.x U hp eps other hg H ann, ht]

variable {F : Type*} [Group F]
  (m₀ : Recording (S.table odd U x.x) F)

include Y neg supp nil hψ hs hu in
theorem previous_classes
    (eps : u j = ε) (other : ∀ a, a ≠ j → (u a).snd = 0)
    {g₀ g₁ : m₀.Q} (hg₀ : m₀.descend.Silent g₀) (hg₁ : m₀.descend.Silent g₁)
    (left : History.Matches m₀ P.M.q₀.val (weights p e P.M.q₀) g₀)
    (right : History.Matches m₀ P.M.q₁.val (weights p e P.M.q₁) g₁)
    (H : Matrix (Fin d) (Fin d) R)
    (ann : ∀ r ∈ RingHom.ker σ.toRingHom, ∀ a b, r * H a b = 0) :
    Δ.map (Read.scalarMap (K.C.residue hm) u sq ch) = Pairing.deform 0 H ↔
      (m₀.descend.value g₁ - m₀.descend.value g₀)ᵀ = H := by
  rw [previous_iff P σ u sq ch neg supp nil α hα ψ hψ basis Y S x U hs hu eps other H ann,
    History.difference_of_matches m₀ hg₀ hg₁ left right]

end Position
end ECPoints.Global.NorthBridge.SwitchInput
#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.previous_iff

#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.previous_classes
