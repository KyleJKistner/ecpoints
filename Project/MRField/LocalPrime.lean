import MRField.WideChoices
import MRField.FullInertia
import MRField.FrobAtSlot

/-! # The actual marking on a split slot has full inertia and trivial decomposition downstairs -/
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
local notation "R" => e.wide hj hd V μ hn t δ y clean z₀
open MRChecks.Quotas

open Change Local Place Frobenius
local notation "K₀" => Arch.number k

theorem split_local (z : ∀ u, fibres u) (u : slots) (w : fibres u)
    (split : (R).split u = true) :
    let v := (R).place u w
    decompAt K₀ v.2 ≤ GKrel K₀ L ∧ Good V p v.1 ∧
      primitiveAt k ((R).θ (Function.update z u w)) v := by
  let v := (R).place u w
  let a := w.val.1
  have hm : e.mainSlot mark₀ u = true := by
    change (if scarceCell (C u) δ (draw z₀ u) then false else e.mainSlot mark₀ u) = true at split
    split at split
    · contradiction
    exact split
  have hf : fresh Auxiliary.split u.val.val := of_decide_eq_true hm
  have hs := kind_at (s := s') (c := c') (i := i) (j := ordinal u.val.val)
    (w := a.val) (zero_lt_one.trans_le e.scale.lower) (a.prop.1.trans (recover hf).symm)
  have hv : finPlace K₀ v.2 = a.val.1 := μ.atPoint _
  have hr : a.val.1.resPrime = v.1 := by
    rw [← hv]
    exact Subtype.ext (resPrime_finPlace K₀ v.2)
  have hg : a.val.1 ∉ s'.S := a.prop.2
  have hC : Clear L v.1 := hr ▸ s'.safe _ hg
  have := s'.gal
  refine ⟨split_decomposition h v.2 hC (by rw [hv];exact hs.2.2.1),hr ▸ clean _ hg,?_⟩
  have hp := e.main_primitive hj hd μ hn (draw (Function.update z u w)) u hm t.1
  have he : e.point hj μ (draw (Function.update z u w)) u = v := by
    change μ.point ((Function.update z u w u).val.1.val) = v
    rw [Function.update_self]
    rfl
  rw [he] at hp
  exact hp

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.split_local
