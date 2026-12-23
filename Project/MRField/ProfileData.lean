import MRField.LocalRecord
import MRField.FilteredCounts

/-! # What remains fixed after conditioning on one record per coordinate -/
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

theorem immovable (u : slots) (hu : e.staticSlot (e.entry hj) u) :
    Subsingleton (fibres u) := by
  constructor
  intro w z
  have h := congrArg Prod.fst (equal_record π₀ y u w z)
  change frozen u.val.val at hu
  simp only [profile,hu,↓reduceIte,Option.some.injEq] at h
  exact Subtype.ext h

theorem active_agree (u : slots) (z w : fibres u) :
    enabled V p m d z.val.1.val ↔ enabled V p m d w.val.1.val := by
  have h := congrArg (fun b => b.2.1) (equal_record π₀ y u z w)
  simpa only [profile,decide_eq_decide] using h

theorem score_agree (u : slots) (z w : ∀ u, fibres u) (H : Block t.2) :
    gain t.2 H (signed (e.localModel hj hd hn (draw z)) t.1) (e.point hj μ (draw z) u) =
    gain t.2 H (signed (e.localModel hj hd hn (draw w)) t.1) (e.point hj μ (draw w) u) := by
  rw [← e.option_eq hj hd V μ hn t u (draw z) H,← e.option_eq hj hd V μ hn t u (draw w) H]
  exact congrFun (congrArg (fun b => b.2.2) (equal_record π₀ y u (z u) (w u))) H

theorem split_enabled (d : ℕ)
    (clean : ∀ v ∉ s'.S, Good V p v.resPrime) (u : slots)
    (hu : e.mainSlot (e.entry hj) u = true) (z : pairs u) : enabled V p m d z.1.val := by
  have hf : fresh Auxiliary.split u.val.val := of_decide_eq_true hu
  have hm := kind_at (s := s') (c := c') (i := i) (j := ordinal u.val.val)
    (w := z.1.val) (zero_lt_one.trans_le e.scale.lower) (z.1.prop.1.trans (recover hf).symm)
  refine ⟨clean _ z.1.prop.2,?_⟩
  intro he
  have hl := Nat.le_of_dvd (pow_pos hp.out.pos _) (orderOf_dvd_of_pow_eq_one he)
  rw [hm.2.2.2] at hl
  exact (pow_lt_pow_right₀ hp.out.one_lt (by omega : m+1-(d+1) < m+1)).not_ge hl

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.score_agree
#print axioms MRField.Sampling.Experiment.split_enabled
