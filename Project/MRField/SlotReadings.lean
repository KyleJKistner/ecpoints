import MRField.LocalPrime
import MRField.WideHistory
import MRField.PrimePassing
import MRField.ReadingLaw

/-! # The fixed quotient and ramification of actual rank histories -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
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
variable (y : Uniform.Record (reportCell (e.boundedCode hj V hd μ hn t) δ (e.staticSlot (e.entry hj))))
local notation "fibres" => Uniform.Cell π₁ y
local notation "draw" => Uniform.forget π₁ y
variable (clean : ∀ v ∉ s'.S, Good V p v.resPrime)
    (z₀ : ∀ u, Uniform.Cell (reportCell (e.boundedCode hj V hd μ hn t) δ
      (e.staticSlot (e.entry hj))) y u)
local notation "R" => e.wide hj hd V μ hn t δ y clean z₀
open MRChecks.Quotas

open Change Local Place Frobenius
local notation "K₀" => Arch.number k
local notation "back" => MulEquiv.toMonoidHom (MulEquiv.symm (Arch.group k))
open MRScout.Residual.Blocks
variable (F₀ : FixedBase V p d l)

theorem on_split (he : (F₀.π.comp back).ker = GKrel K₀ L)
    (u : slots) (z : ∀ u, fibres u) :
    split_ready t.2 R F₀ u z := by
  intro w hs
  obtain ⟨hdc,hg,hp⟩ := e.split_local hj hd V μ hn t δ y clean z₀ z u w hs
  refine ⟨?_,hg,hp⟩
  rintro g ⟨t',ht',rfl⟩
  change t' ∈ (F₀.π.comp back).ker
  rw [he]
  exact hdc ht'

theorem on_history (he : (F₀.π.comp back).ker = GKrel K₀ L)
    (odd : 2 < p) (hb : Auxiliary.Estimates s' a U x i B)
    (H : Block t.2) (r : Finset slots) (u : slots) (hu : u ∉ r) (hl : (R).live u)
    (z : ∀ u, fibres u) (q : ℕ)
    (hs : Nat.card F₀.group * Nat.card H.H ^ (Nat.card H.H * q) ≤ B)
    [Fintype (e.Slot u.val)] :
    sample_base t.2 H R F₀ r z (fun w : e.Slot u.val => w.val.1) q (8*width i) := by
  intro Γ _ _ π f hπ hf lc bound silent
  have hker : (f.comp (π.comp back)).ker = GKrel K₀ L := by
    rw [← he]
    exact congrArg MonoidHom.ker (MonoidHom.ext (fun g => hf (back g)))
  have hfree : ¬ frozen u.val.val := fun h => hl.1 (Or.inl h)
  exact e.slot_sample odd hb (e.withLabels hj hn (draw z)) u.val hfree
    (hπ.comp (Arch.group k).symm.surjective) hker (bound.trans hs)
    (lc.comp_continuous (Arch.continuous_back k))
    (e.silent_history hj hd V μ hn t δ y clean z₀ r u hu hl z he silent)

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.on_split
#print axioms MRField.Sampling.Experiment.on_history
