import Bridge.NorthPrefixPosition

/-!
# A concrete arithmetic coefficient test

The input is the mixed realization already supplied by simultaneous
presentation. Given a position, the user of the test supplies the
nilpotent coefficient algebra, its parameters, and old global columns
lifting the same basis. Everything concerning the comparison at the
marked places is computed here.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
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
  {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
  (D : SwitchInput E p ι) [Fintype D.s] (K : Coef.Model p.val p.val)
  (odd : 2 < p.val) {m : ℕ} (hm : 0 < m)

local notation "A" => Signed.matrix E p D.hp D.good K.C K.complete D.χ
local notation "G" => Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet
local notation "Q" => fixedDiagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet m
  D.ψ D.lcψ D.fixed
local notation "δ" => Signed.multiplier E p D.hp D.good K.C K.complete

structure Realization
    (b : Basis d (ZMod p) (GlobalSelmer (G))) (Δ : Matrix d d (Frame.B K.C m ι)) where
  n : ℕ
  hn : 0 < p.val ^ (n+1)
  prime : Surjective (Int.cast : ℤ → ZMod p)
  φ : ZMod (p.val ^ (n+1)) →+* Frame.B K.C m ι
  source : Chart.Family (reduceV K.C hm ι) (RingHom.ker (Frame.ρ K.C hm ι))
    (form (Frame.B K.C m ι)) (bigChar K.C (δ) ι m) (form (ZMod p)) (smallChar K.C (δ))
    (Q).source (G)
  input : (Prime.normalized D.hp point D.M odd D.M.q₀ n).Input hn φ
    (transition K.C hm (A) (ν D.ψ) (δ) prime) source
  realizes : input.model.Realizes b Δ

namespace Position
variable {D K odd hm} {j : ι} {e : Embeddings} (P : Position D j e)
  {b : Basis d (ZMod p) (GlobalSelmer
    (Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet))}
  {Δ : Matrix d d (Frame.B K.C m ι)} (Y : Realization D K odd hm b Δ)
  {R : Type} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  (σ : R →ₐ[ZMod p] ZMod p)
  (u : ι → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  (neg : ∀ a, star (u a).fst = -(u a).fst)
  (supp : Supported E p D u P.S.earlier)

abbrev action (K : Coef.Model p.val p.val) :=
  prefixAction E p D P.i P.kept K P.M P.S P.quiet σ u sq ch neg supp

include Y in
theorem short :
    Constants.Short (smaller E p D P.i P.kept K P.M) (form (ZMod p))
      (Prime.character (kept_p E p D P.kept)) :=
  short_kept E p D P.i P.kept K P.M odd hm Y.n Y.prime Y.input

variable [Finite R] [FiniteDimensional (ZMod p) R]
  {l : ℕ} (nil : RingHom.ker σ.toRingHom ^ (l+1) = ⊥)
  (x : OldContinuous.Columns (P.action σ u sq ch neg supp K).diagram d)

local notation "B" => action P σ u sq ch neg supp K
local notation "Z" => Prefix.Action.target (B) odd nil (short P Y) x

def Given : Prop :=
  ∀ i, ∃ z : selmerCycles (G), z.val = (B).rows x i ∘ project P.i ∧ classOfGlobal (G) z = b i

theorem canonical (pt : e = point)
    (eps : u j = ε) (other : ∀ a, a ≠ j → (u a).snd = 0)
    (reps : Given P (b := b) σ u sq ch neg supp x)
    (high : letI := P.fs
      ∀ a b, (Z) a b ∈ RingHom.ker σ.toRingHom ^ l) :
    letI := P.fs
    Δ.map (Read.scalarMap (K.C.residue hm) u sq ch) = Pairing.deform 0 (Z) := by
  have mat : P.S.Matched point := Eq.mp (congrArg P.S.Matched pt) P.matched
  have sl (g : GKS (supQ D.s)) : P.S.delta point (.ofMul (project P.i g)) = D.ψ j (.ofMul g) :=
    (DFunLike.congr_fun (congrArg P.S.delta pt).symm _).trans (P.slope g)
  let := P.fs
  exact prefix_read E p D P.i P.kept K P.M odd hm Y.n Y.prime Y.input Y.realizes
    u sq ch j eps other P.S (B) x (fun v hv => D.hquiet _ (P.quiet v hv)) mat sl
    (prefixAction_apply E p D P.i P.kept K P.M P.S P.quiet σ u sq ch neg supp) nil reps high

end Position
end ECPoints.Global.NorthBridge.SwitchInput

#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.short
#print axioms ECPoints.Global.NorthBridge.SwitchInput.Position.canonical
