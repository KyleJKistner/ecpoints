import MRField.PricedEvent

/-! # Escaping rank violates a fixed tail bound along the same prime experiments -/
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
open Experiment SAV Ambient MRChecks.Quotas

namespace Series
variable (V : AbVar k) {d l : ℕ} {s' : Setup h (p^(m+1))}
    {c' : Atom (Arch.number k) (p^(m+1)) → A}
    (T : Series s' c' (atLayer V p d (m+1)) a b J ε)

theorem priced (hd : d < m+1) (hb : 0 < b) (he : 0 < ε) (hn : 1 < p^(m+1))
    (ho : optimal V p d l) (hT : T.escape V) (P : Bounds)
    {η : ℝ} (hη : costCount V p d l * η ≤ ε/8) :
    ∃ r : ℕ, ∀ᶠ q in atTop, ∃ j : ℕ, ∃ hj : Sum.inr (j,none) ∈ (T.trial q).T,
      ∀ μ : Places k (p^(m+1)), ∃ t : Bool × Candidates V p d l,
        (T.trial q).charged hj V hd μ hn r P η t := by
  have he' : 0 < ε/8 := by positivity
  obtain ⟨r,hr⟩ := exists_nat_gt (totalCost V p d l P / (ε/8))
  have hc := (div_lt_iff₀' he').mp hr
  refine ⟨r,?_⟩
  filter_upwards [T.enough hb 1,T.error.eventually (gt_mem_nhds he'),
    hT l (2*(r + stepSize V p d * (s'.S.card+1)))] with q hq hw ht
  let e := T.trial q
  let j := (e.first hq).which 0
  have hj : Sum.inr (j,none) ∈ e.T := (e.first hq).present 0
  refine ⟨j,hj,fun μ => ?_⟩
  have hy := e.dense_product hj hd V μ hn r ho (by positivity : 0 ≤ ε/2) ht
    (fun _ h => h.2)
  change 8*width (T.index q) < ε/8 at hw
  apply e.select_charged hj hd V μ hn P r _ hy
  · exact hc.le.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith))
  · linarith

end Series
end Sampling
end MRField
#print axioms MRField.Sampling.Series.priced
