import MRField.ProfileData
import MRField.ChoicesBound

/-! # The arithmetic rank process on a chosen conditional product -/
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
local notation "π₀" => e.profile hj V hd μ hn t
variable (y : Uniform.Record (e.profile hj V hd μ hn t))
local notation "fibres" => Uniform.Cell π₀ y
local notation "draw" => Uniform.forget π₀ y
variable (clean : ∀ v ∉ s'.S, Good V p v.resPrime) (z₀ : ∀ u, Uniform.Cell (e.profile hj V hd μ hn t) y u)
local notation "mark₀" => e.entry hj

def layout (clean : ∀ v ∉ s'.S, Good V p v.resPrime) (z₀ : ∀ u, fibres u) :
    Choices t.2 fibres where
  θ z := signed (e.localModel hj hd hn (draw z)) t.1
  place _ w := μ.point w.val.1.val
  fixed := univ.filter fun u => e.staticSlot mark₀ u ∧ e.useSite hj V (draw z₀) d u
  live u := ¬ e.staticSlot mark₀ u ∧ e.useSite hj V (draw z₀) d u
  split := e.mainSlot mark₀
  base := z₀
  isolated u hu := e.immovable hj hd V μ hn t y u (mem_filter.mp hu).2.1
  disjoint _ hu h := h.1 (mem_filter.mp hu).2.1
  varies u hu := by
    refine ⟨?_,e.split_enabled hj V d clean u hu (draw z₀ u)⟩
    have hf : fresh Auxiliary.split u.val.val := of_decide_eq_true hu
    change ¬ frozen u.val.val
    rw [← recover hf]
    simp [frozen]
  distinct x := e.point_inj hj μ (draw x)
  determines x z u he :=
    e.determines_at hj hd μ hn (z := draw x) (y := draw z) u (congrArg Subtype.val he) t.1
  gains H u z := e.score_agree hj hd V μ hn t y u z z₀ H

local notation "R" => e.layout hj hd V μ hn t y clean z₀

theorem layout_all (z : ∀ u, fibres u) :
    (R).sites univ z = e.positions hj V d μ (draw z) univ := by
  have he : (R).indices univ = univ.filter (e.useSite hj V (draw z) d) := by
    ext u
    have h : e.useSite hj V (draw z₀) d u ↔ e.useSite hj V (draw z) d u :=
      e.active_agree hj hd V μ hn t y u (z₀ u) (z u)
    constructor
    · intro hu
      refine mem_filter.mpr ⟨mem_univ _,h.mp ?_⟩
      rcases mem_union.mp hu with hf|hl
      · exact (mem_filter.mp hf).2.2
      · exact (mem_filter.mp hl).2.2
    intro hu
    have hm := h.mpr (mem_filter.mp hu).2
    apply mem_union.mpr
    by_cases hf : e.staticSlot mark₀ u
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,hf,hm⟩)
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,hf,hm⟩)
  rw [Choices.sites,he]
  rfl

theorem layout_fixed :
    ((R).fixed.card : ℝ) ≤ a*((i/J:ℕ):ℝ) :=
  e.static_size mark₀ _ (fun _ hu => (mem_filter.mp hu).2.1)

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.layout_all
#print axioms MRField.Sampling.Experiment.layout_fixed
