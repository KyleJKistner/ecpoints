import MRField.WideTests
import MRField.PricedEscape

/-! # Excluding growth of the residual rank using only large cells -/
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

theorem control (hd : d < m+1) (hb : 0 < b) (he : 0 < ε) (hn : 1 < p^(m+1))
    (ho : optimal V p d l) (P : Bounds) (clean : ∀ v ∉ s'.S, Good V p v.resPrime)
    {ρ η δ : ℝ} (hrate : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hcost : costCount V p d l * η ≤ ε/8)
    (hc : ∀ N : Candidates V p d l, Nat.card (Code V N) * δ ≤ ρ*η)
    (room : ∀ N : Candidates V p d l, SpaceFor a b J (budgetSize N) P ρ)
    (hl : ∀ N : Candidates V p d l, Choices.Large (N := N) P)
    (hs : ∀ᶠ q in atTop, ∀ (j : ℕ) (hj : Sum.inr (j,none) ∈ (T.trial q).T),
      ∃ μ : Places k (p^(m+1)), ∀ t : Bool × Candidates V p d l,
        (T.trial q).widePass hj hd V μ hn t δ clean P) :
    ¬ T.escape V := by
  intro h
  obtain ⟨r,hr⟩ := T.priced V hd hb he hn ho h P hcost
  have ht : Tendsto (fun q => b*(T.index q:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp T.long).const_mul_atTop hb
  obtain ⟨q,⟨j,hj,hq⟩,hh,hi⟩ := (hr.and (hs.and (ht.eventually (eventually_ge_atTop 4)))).exists
  obtain ⟨μ,hμ⟩ := hh j hj
  obtain ⟨t,ht⟩ := hq μ
  exact (T.trial q).no_charged hj hd V μ hn t δ clean P hb hi hrate hη hδ
    (hc t.2) (room t.2) (hl t.2) r (hμ t) ht

end Series
end Sampling
end MRField
#print axioms MRField.Sampling.Series.control
