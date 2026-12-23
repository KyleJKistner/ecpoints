import MRField.SamplingBounds
import MRField.SlotReadings
import MRField.ConditionalStrike

/-! # Rank strikes for the product of actual allowed choices -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 6800
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}

namespace Experiment
open Symbols Finset
open scoped BigOperators
open Ambient Orbit
variable {s' : Setup h (p^(m+1))}
    (e : Experiment s' Auxiliary.byOrder E x U a b i J ε) (hj : Sum.inr (j,none) ∈ e.T)
    {d l : ℕ} (hd : d < m+1) (V : SAV.AbVar k)
local notation "slots" => e.Retained (e.entry hj)
local notation "pairs" => e.Decorated (e.entry hj)
local notation "q₀" => p^(m+1)
open Uniform Function
variable (μ : Places k (p^(m+1))) (hn : 1 < p^(m+1)) (t : Bool × Candidates V p d l)
variable (δ : ℝ)
local notation "mark₀" => e.entry hj
local notation "flags" => e.staticSlot mark₀
local notation "C" => e.boundedCode hj V hd μ hn t
local notation "π₁" => reportCell C δ flags
variable (clean : ∀ v ∉ s'.S, Good V p v.resPrime)
open MRChecks.Quotas

open Change Local Place Frobenius
local notation "K₀" => Arch.number k
local notation "back" => MulEquiv.toMonoidHom (MulEquiv.symm (Arch.group k))
open MRScout.Residual.Blocks
variable (F₀ : FixedBase V p d l)

theorem actual_strikes (he : (F₀.π.comp back).ker = GKrel K₀ L)
    (odd : 2 < p) (hb : Auxiliary.Estimates s' a U x i B)
    {c₀ q : ℕ} {P : Bounds} {ξ : ℝ}
    (hc : ∀ H : Block t.2, covered t.2 H F₀.π odd c₀)
    (hs : Sufficient F₀ δ ξ B c₀ q P t.2)
    (hξ : 8*width i ≤ ξ) :
    e.widePass hj hd V μ hn t δ clean P := by
  let _ : ∀ u, Fintype (pairs u) := e.enumerate hj
  dsimp only [widePass]
  intro y z₀ H r u hu hl z hi gap
  let _ : Fintype (e.Slot u.val) := @Fintype.ofFinite _ (e.options u.val).2
  let Q := e.wide hj hd V μ hn t δ y clean z₀
  have law := e.on_history hj hd V μ hn t δ y clean z₀ F₀ he odd hb H r u hu hl z q (hs.mass H)
  have ready := e.on_split hj hd V μ hn t δ y clean z₀ F₀ he u z
  have hsize := report_size C δ flags y u (z₀ u) hl.1
  exact conditional_strike t.2 H Q F₀ odd r u z (fun w : e.Slot u.val => w.val.1)
    q (8*width i) δ P hu hl ready law (M := Circle q₀) Subtype.val Subtype.val_injective
    (fun w => μ.atPoint _) hsize ((add_le_add le_rfl hξ).trans (hs.error H)) (hc H) hs.total
    (hs.first H) (hs.second H) hi gap

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.actual_strikes
