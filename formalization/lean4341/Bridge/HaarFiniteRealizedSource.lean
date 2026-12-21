import Bridge.HaarFiniteRealized

/-!
# A concrete source over the selected ramification support

The field, baseline, variations and auxiliary marks are fixed before
the precision is chosen. This retains the same residual basis.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 420000
set_option maxRecDepth 9300

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer.ResidualRows
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Curve
open ECPoints.Global ECPoints.Global.RelativeVariety Residues ECPoints.Global.NorthBridge
open Selmer Selmer.Primitive Selmer.KummerPreimage Selmer.Normalize
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic Matrix
open Filter Function Topology ECPoints.PrimePowerSwitch
open scoped Classical Fin.CommRing ECPoints.Tate


variable {p : Nat.Primes} {k : ℕ} {I : Type}
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (χ : ProfileChar p k) (δ : I → ProfileChar p k)

local notation "K" => Coef.standard p.val k
local notation "ξ" => decode p k χ
local notation "θ" => (fun i => decode p k (δ i))
local notation "N" => p.val ^ (k + 1)

structure SwitchSource where
  sites : Set Nat.Primes
  finite : Fintype sites
  marks : Prime.Marks sites
  includes : characterSupport E χ δ ⊆ sites
  support : sites = characterSupport E χ δ ∪ markedSet marks
  good : ∀ q ∉ sites, Ramification.Good E q
  baseline : Additive (GKS (supQ sites)) →+ Fin (N)
  lc : LC₁ (𝓝) (fun g => baseline (.ofMul g))
  original : Higher.absolute p k baseline = (ξ)
  changeBy : I → Additive (GKS (supQ sites)) →+ Fin (N)
  cont : ∀ i, LC₁ (𝓝) (fun g => changeBy i (.ofMul g))
  actual : ∀ i, Higher.absolute p k (changeBy i) = (θ) i
  fixed : ∀ v : sites, ¬Quiet E p v.val → ∀ g,
    ν changeBy ((Prime.sites point marks).loc v g) = 1
  silent : Quiet E p marks.q₀.val

theorem source_exists [Fintype I] (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
    (hc : IsLocallyConstant χ) (ht : ∀ i, IsLocallyConstant (δ i))
    (h : LocalSwitches E χ δ) : Nonempty (SwitchSource E χ δ) := by
  obtain ⟨s, hs, sub, M, he, hq⟩ := append_quiet E p odd hi
    (characterSupport_finite E χ δ hc ht) 1 (by decide)
  have hp : p ∈ s := sub (Or.inl (Or.inl rfl))
  have good (q : Nat.Primes) (ho : q ∉ s) : Ramification.Good E q :=
    Classical.byContradiction (fun hn => ho (sub (Or.inl (Or.inr hn))))
  obtain ⟨α, hα, eq⟩ := factors_on (s := s) χ hc
    (fun _ ho hr => ho (sub (Or.inr (Or.inl hr))))
  have rest (i : I) : Higher.Factors p k ((θ) i) s :=
    factors_on (δ i) (ht i) (fun _ ho hr => ho (sub (Or.inr (Or.inr ⟨i, hr⟩))))
  choose ψ lcψ heψ using rest
  let Q : Set s := {v | Quiet E p v.val}
  have fixed : ∀ v ∉ Q, ∀ g, ν ψ ((Prime.sites point M).loc v g) = 1 := by
    intro v hv g
    apply (unchanged _ _).mpr
    intro i
    have hmem : v.val ∈ characterSupport E χ δ := by
      have hs' : v.val ∈ characterSupport E χ δ ∪ markedSet M := he ▸ v.property
      exact hs'.resolve_right (fun hm => hv (hq _ hm).2.1)
    exact (Higher.factors_loc p k ((θ) i) (ψ i) (heψ i) v.val g).trans
      (decode_zero_of_one _ _ (h.fixed i v.val (h.retained E χ δ _ hmem hv) g))
  have h0 : M.q₀ ∈ Q := (hq _ (show M.q₀.val ∈ markedSet M from Or.inl rfl)).2.1
  exact ⟨⟨s, hs.fintype, M, sub, he, good, α, hα, eq, ψ, lcψ, heψ, fixed, h0⟩⟩

namespace SwitchSource
variable {E χ δ} (S : SwitchSource E χ δ)

theorem prime : p ∈ S.sites := S.includes (Or.inl (Or.inl rfl))

def quiet : Set S.sites := {v | Quiet E p v.val}

theorem pulled [Fintype I] :
    Higher.pulled p k S.baseline S.changeBy = total (ξ) (θ) := by
  funext e
  apply AddMonoidHom.ext
  intro g
  change total S.baseline S.changeBy e (.ofMul (π S.sites g.toMul)) =
    total (ξ) (θ) e (.ofMul g.toMul)
  rw [total_apply, total_apply]
  exact congrArg₂ (· + ·) (DFunLike.congr_fun S.original g)
    (Finset.sum_congr rfl fun i _ => congrArg (e i * ·) (DFunLike.congr_fun (S.actual i) g))

def size : ℕ := Module.finrank (ZMod p)
    (GlobalSelmer (Higher.diagram E p k S.prime S.good (K) S.baseline S.lc S.marks S.quiet))

theorem size_eq (odd : 3 ≤ p.val) :
    S.size = ECPoints.Conductor.Primitive.size E p k (ξ) := by
  have h := (Higher.residualEquiv E p k S.prime S.good (K) S.baseline S.lc
    S.marks S.quiet odd (fun _ hv => hv)).finrank_eq
  rw [S.original] at h
  exact h

variable [Fintype I] [DecidableEq I]

/-- The equality in the dimension index only transports the matrix type. -/
def realizes (odd : 3 ≤ p.val) {d : ℕ} (n : ℕ)
    (A : FiniteSwitchMatrix p k d (n + 1) I) : Prop :=
  letI := S.finite
  ∃ hd : d = S.size, HasRealization E p k S.prime S.good S.baseline S.lc
    S.marks S.quiet S.changeBy S.cont S.fixed (fun _ hv => hv) odd S.silent n
      (cast (congrArg (fun z => FiniteSwitchMatrix p k z (n + 1) I) hd) A)

theorem at_level (odd : 3 ≤ p.val) {d : ℕ} (hd : S.size = d) (n : ℕ) :
    ∃ A : FiniteSwitchMatrix p k d (n + 1) I, S.realizes odd n A ∧
      FinitePresent E (total (ξ) (θ)) n A := by
  subst d
  let := S.finite
  obtain ⟨A, hw, hp⟩ := realized_at_level E p k S.prime S.good S.baseline S.lc
    S.marks S.quiet S.changeBy S.cont S.fixed (fun _ hv => hv) odd S.silent n
  refine ⟨A, ⟨rfl, hw⟩, ?_⟩
  rw [← S.pulled]
  exact hp

end SwitchSource
end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.source_exists
#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.pulled
#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.size_eq
#print axioms ECPoints.Conductor.HaarFinite.SwitchSource.at_level
