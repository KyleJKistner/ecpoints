import Bridge.NorthHistoryReuse

/-!
# The old vanishing test has no dependence on later ambient data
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


variable {s : Set Nat.Primes} (hs : s = P.S.earlier)

include Y neg supp nil hψ hs in
theorem lift_iff
    (eps : u j = ε) (other : ∀ a, a ≠ j → (u a).snd = 0) :
    Δ.map (Read.oldMap (K.C.residue hm) u sq ch) = 0 ↔
      ∃ S : Source E p s α ψ, Nonempty (S.Lift σ basis) := by
  subst s
  let T := source P Y σ u sq ch neg supp nil α hα ψ hψ
  rw [old_iff P Y σ u sq ch neg supp nil eps other]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨T,⟨⟨x,(given_iff P σ u sq ch neg supp x α hα basis).mp hx⟩⟩⟩
  rintro ⟨S,⟨x⟩⟩
  let y := Source.Lift.move T x
  exact ⟨y.x,(given_iff P σ u sq ch neg supp y.x α hα basis).mpr y.reps⟩

include Y neg supp nil hψ hs in
theorem fixed_lift_iff (S : Source E p s α ψ)
    (eps : u j = ε) (other : ∀ a, a ≠ j → (u a).snd = 0) :
    Δ.map (Read.oldMap (K.C.residue hm) u sq ch) = 0 ↔ Nonempty (S.Lift σ basis) := by
  rw [lift_iff P σ u sq ch neg supp nil α hα ψ hψ basis Y hs eps other]
  exact ⟨fun ⟨_,⟨x⟩⟩ => ⟨Source.Lift.move S x⟩, fun h => ⟨S,h⟩⟩

end Position
end ECPoints.Global.NorthBridge.SwitchInput
#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.lift_iff
#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.fixed_lift_iff
