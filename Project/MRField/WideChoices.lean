import MRField.WideScore
import MRField.ChoicesBound

/-! # Rank process with all small conditional cells held fixed -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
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
variable {s' : Setup h (p^(m+1))} {c' : Atom (Arch.number k) (p^(m+1)) → A}
    (e : Experiment s' c' E x U a b i J ε) (hj : Sum.inr (j,none) ∈ e.T)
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

def wide (clean : ∀ v ∉ s'.S, Good V p v.resPrime) (z₀ : ∀ u, fibres u) :
    Choices t.2 fibres where
  θ z := signed (e.localModel hj hd hn (draw z)) t.1
  place _ w := μ.point w.val.1.val
  fixed := univ.filter fun u => pinned C δ flags u (draw z₀ u) ∧ e.useSite hj V (draw z₀) d u
  live u := ¬ pinned C δ flags u (draw z₀ u) ∧ e.useSite hj V (draw z₀) d u
  split u := if scarceCell (C u) δ (draw z₀ u) then false else e.mainSlot mark₀ u
  base := z₀
  isolated u hu := pinned_unique C δ flags y u (z₀ u) (mem_filter.mp hu).2.1
  disjoint _ hu h := h.1 (mem_filter.mp hu).2.1
  varies u hu := by
    split at hu
    · contradiction
    next hr =>
      refine ⟨not_or.mpr ⟨?_,hr⟩,e.split_enabled hj V d clean u hu (draw z₀ u)⟩
      have hf : fresh Auxiliary.split u.val.val := of_decide_eq_true hu
      change ¬ frozen u.val.val
      rw [← recover hf]
      simp [frozen]
  distinct x := e.point_inj hj μ (draw x)
  determines x z u he :=
    e.determines_at hj hd μ hn (z := draw x) (y := draw z) u (congrArg Subtype.val he) t.1
  gains H u z := e.wide_score hj hd V μ hn t δ y u z z₀ H

local notation "R" => e.wide hj hd V μ hn t δ y clean z₀

theorem wide_all (z : ∀ u, fibres u) :
    (R).sites univ z = e.positions hj V d μ (draw z) univ := by
  have he : (R).indices univ = univ.filter (e.useSite hj V (draw z) d) := by
    ext u
    have h : e.useSite hj V (draw z₀) d u ↔ e.useSite hj V (draw z) d u :=
      e.wide_active hj hd V μ hn t δ y u (z₀ u) (z u)
    constructor
    · intro hu
      refine mem_filter.mpr ⟨mem_univ _,h.mp ?_⟩
      rcases mem_union.mp hu with hf|hl
      · exact (mem_filter.mp hf).2.2
      · exact (mem_filter.mp hl).2.2
    intro hu
    have hm := h.mpr (mem_filter.mp hu).2
    apply mem_union.mpr
    by_cases hf : pinned C δ flags u (draw z₀ u)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hf,hm⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,hf,hm⟩)
  rw [Choices.sites,he]
  rfl

end Experiment
end Sampling
end MRField

#print axioms MRField.Sampling.Experiment.wide_all
