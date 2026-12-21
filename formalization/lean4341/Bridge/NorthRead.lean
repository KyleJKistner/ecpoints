import Bridge.NorthFixed
import Bridge.PrimeFixedSigned

/-!
# The mixed reading on the arithmetic switch input

One matrix and one normalized realization on the full support may be
used for all admissible smaller supports. Only the signs of the old
prefix and of the chosen coordinate enter the action comparison.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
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
  {R Γ d : Type*} [CommRing R] [StarRing R] [Finite R] [Algebra (ZMod p) R]
  [Group Γ] [Fintype d] [DecidableEq d]
  (u : ι → R[ε]) (sq : ∀ j, u j ^ 2 = 0) (ch : (p.val : R[ε]) = 0)
  (j : ι) (eps : u j = ε) (other : ∀ l, l ≠ j → (u l).snd = 0)
  {π : GKS (supQ s) →* Γ} (lc : LC₁ (𝓝) π)
  {c : Cochain (form R) Γ d} (dir : Direction Γ R)
  {ξ : GKS (supQ s) →* ZMod p}
  (jred : JetReduction c π (form (ZMod p)) (kept_action E p D kept))
  (pr : ∀ x l, jred.p x l = jred.ρ (x l))
  (scal : ∀ g, c.χ (π g) = algebraMap (ZMod p) R (ξ g))
  (slope : ∀ g, dir.ψ (π (project i g)) = ((D.ψ j (.ofMul g)).val : R))
  (base : ∀ g x, c.L (π (project i g)) x = («prefix» u sq ch (ν D.ψ g)).fst •
    (((Signed.matrix E p D.hp D.good K.C K.complete D.χ g).map K.C.ρ).map (algebraMap (ZMod p) R) *ᵥ x))

local notation "A" => Signed.matrix E p D.hp D.good K.C K.complete D.χ
local notation "G" => Signed.diagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet
local notation "Q" => fixedDiagram E p D.hp D.good K.C K.complete D.χ D.lc D.M D.quiet m
  D.ψ D.lcψ D.fixed
local notation "W" => smaller E p D i kept K M
local notation "δ" => Signed.multiplier E p D.hp D.good K.C K.complete
local notation "T" => Prime.normalized D.hp point D.M odd D.M.q₀ n
local notation "ρ₀" => transition K.C hm (A) (ν D.ψ) (δ) prime
local notation "k" => ZMod p

include eps other pr scal slope base in
theorem reading
    {source : Chart.Family (reduceV K.C hm ι) (RingHom.ker (Frame.ρ K.C hm ι))
      (form (Frame.B K.C m ι)) (bigChar K.C (δ) ι m) (form (ZMod p)) (smallChar K.C (δ))
      (Q).source (G)}
    (Y : (T).Input hn φ (ρ₀) source)
    {b : Basis d (ZMod p) (GlobalSelmer (G))} {Δ : Matrix d d (Frame.B K.C m ι)}
    (src : Y.model.Realizes b Δ)
    (eq : ξ = Prime.character (kept_p E p D kept))
    {x : d → GKS (supQ s) → Jet.V R (Two → R)} {Z : Matrix d d R}
    (marked : letI := JetRing.maximal_alg jred.ρ
      ∀ fix : Constants.Fixed (W) (Read.sectionJet (ZMod p) R) ((Jet.L c dir).comp π),
      ActionSwitch.Endpoint (Constants.jet_diagram (W) (Read.inc (ZMod p) R) lc dir fix)
        (Jet.form (form R))
        (Excision.shift point M (Excision.normalized point M (kept_p E p D kept) odd) eq)
        (JetRing.m jred.ρ.toRingHom) x Z)
    (reps : ∀ j, ∃ z : selmerCycles (G), z.val = jred.jet ∘ (x j ∘ project i) ∧
      classOfGlobal (G) z = b j)
    {l : ℕ} (nil : RingHom.ker jred.ρ.toRingHom ^ (l+1) = ⊥)
    (high : ∀ j h, Z j h ∈ RingHom.ker jred.ρ.toRingHom ^ l) :
    Δ.map (Read.scalarMap (K.C.residue hm) u sq ch) = Pairing.deform 0 Z := by
  exact Read.signed E p i M D.M (kept_p E p D kept) odd (omitted E p D kept)
    (K.C.residue hm) u sq ch (residual_project E p D i kept K) lc dir (Q) D.M.q₀ n Y
    src jred pr scal (residual_prime E p D K) (baseline_omitted E p D kept K m)
    (silent_omitted E p D kept K) (short E p D K) (active E p D K)
    j eps other (fun g => D.ψ j (.ofMul g)) (fun _ => rfl) slope base eq marked reps nil high

end ECPoints.Global.NorthBridge.SwitchInput

#print axioms ECPoints.Global.NorthBridge.SwitchInput.reading
