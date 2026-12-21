import Bridge.PrimeWeightOld
import Bridge.NorthPrefixRead

/-!
# The actual prime-switch reading with free amplitudes

Both quiet coordinates carry the amplitudes of the given switch.
Only the finite quotient generators vary in computing the comparison.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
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
  [Fintype s] [Fintype D.s] (odd : 2 < p.val)
  {m : ℕ} (hm : 0 < m) (n : ℕ) {hn : 0 < p.val ^ (n+1)}
  (prime : Surjective (Int.cast : ℤ → ZMod p))
  {φ : ZMod (p.val ^ (n+1)) →+* Frame.B K.C m ι}
local notation "A" => Signed.matrix E p D.hp D.good K.C K.complete D.χ
local notation "G" => Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet
local notation "Q" => fixedDiagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet m
  D.ψ D.lcψ D.fixed
local notation "W" => smaller E p D i kept K M
local notation "δ" => Signed.multiplier E p D.hp D.good K.C K.complete
local notation "T" => Prime.normalized D.hp point D.M odd D.M.q₀ n
local notation "ρ₀" => transition K.C hm (A) (ν D.ψ) (δ) prime
local notation "k" => ZMod p


variable {source : Chart.Family (reduceV K.C hm ι) (RingHom.ker (Frame.ρ K.C hm ι))
      (form (Frame.B K.C m ι)) (bigChar K.C (Signed.multiplier E p D.hp D.good K.C K.complete) ι m) (form (ZMod p)) (smallChar K.C (Signed.multiplier E p D.hp D.good K.C K.complete))
      (fixedDiagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet m D.ψ D.lcψ D.fixed).source
      (Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet)}
  (Y : (Prime.normalized D.hp point D.M odd D.M.q₀ n).Input hn φ
    (transition K.C hm (Signed.matrix E p D.hp D.good K.C K.complete D.χ) (ν D.ψ)
      (Signed.multiplier E p D.hp D.good K.C K.complete) prime) source)

open Marked.FieldModel
variable {R d : Type} [CommRing R] [StarRing R] [Finite R] [Algebra (ZMod p) R]
  [FiniteDimensional (ZMod p) R] [Fintype d] [DecidableEq d] [DecidableEq s]
  {b : Basis d (ZMod p) (GlobalSelmer
      (Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet))}
  {Δ : Matrix d d (Frame.B K.C m ι)} (src : Y.model.Realizes b Δ)
  (u : ι → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  (j : ι) (eps : u j = ε) (other : ∀ l, l ≠ j → (u l).snd = 0)
  (S : Prefix.Stage p M) {σ : R →ₐ[ZMod p] ZMod p}
  (B : Prefix.Action point S (smaller E p D i kept K M) σ)
  (x : OldContinuous.Columns B.diagram d)
  (quiet : ∀ v : s, selected M S.prior v → Quiet E p v.val)
  (e : Embeddings) (matched : S.Matched e)
  (slope : ∀ g, S.delta e (.ofMul (project i g)) = D.ψ j (.ofMul g))
  (base : ∀ g x, B.β (project S.keep (project i g)) x = («prefix» u sq ch (ν D.ψ g)).fst •
    (((Signed.matrix E p D.hp D.good K.C K.complete D.χ g).map K.C.ρ).map
      (algebraMap (ZMod p) R) *ᵥ x))
  {l : ℕ} (nil : RingHom.ker σ.toRingHom ^ (l+1) = ⊥)
  (reps : ∀ j, ∃ z : selmerCycles
      (Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet),
      z.val = B.rows x j ∘ project i ∧ classOfGlobal
      (Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet) z = b j)

local notation "H" => short_kept E p D i kept K M odd hm n prime Y
local notation "J" => Prefix.Action.table B odd nil (H) x
local notation "P" => Prefix.Action.record B odd nil (H) x
local notation "r₀" => Prefix.Action.reduction B odd nil (H) x
local notation "dir" => Prefix.Action.weighted_dir B odd nil (H) x e
local notation "Z" => Prefix.Action.weighted_target B odd nil (H) x e

include src eps other quiet matched slope base reps in
theorem weighted_read (high : ∀ a b, (Z) a b ∈ RingHom.ker σ.toRingHom ^ l) :
    Δ.map (Read.scalarMap (K.C.residue hm) u sq ch) = Pairing.deform 0 (Z) := by
  have eq := (P).realize.line (kept_p E p D kept)
  have scale (g : GKS (supQ s)) : (J).descend.χ ((J).π g) =
      algebraMap (ZMod p) R (((P).roots.χ (P).model.action).comp (J).π g) := by
    rw [eq]
    exact B.scale odd nil (H) x g
  have basis := basis_quiet E p odd point (residual_prime E p D K)
    M D.M i (G) (residual_project E p D i kept K) (omitted E p D kept)
    (fun v hv => by rw [silent_omitted E p D kept K v hv]; rfl)
    b (B.lifted x) (fun j => by rw [B.lifted_single]; exact reps j)
  have dims := Constants.restrict_dims point M D.M i (G) (residual_project E p D i kept K) Y.dims
  have sig (g : GKS (supQ D.s)) :
      (dir).ψ ((J).π (project i g)) = ((D.ψ j (.ofMul g)).val : R) := by
    rw [B.weighted_slope,slope]
  have rep (g : GKS (supQ D.s)) (z : Two → R) :
      (J).descend.L ((J).π (project i g)) z = («prefix» u sq ch (ν D.ψ g)).fst •
      ((((A) g).map K.C.ρ).map (algebraMap (ZMod p) R) *ᵥ z) := by
    rw [B.apply]
    exact base g z
  refine reading E p D i kept K M odd hm n prime u sq ch j eps other (P).lc
    (dir) (r₀) (fun _ _ => rfl) scale sig rep Y src eq (x := B.columns x) ?_ reps nil high
  exact B.weighted_endpoint odd nil (H) x e E (fun _ => action_prime E p _ _)
    quiet matched dims basis

end ECPoints.Global.NorthBridge.SwitchInput
#print axioms ECPoints.Global.NorthBridge.SwitchInput.weighted_read
