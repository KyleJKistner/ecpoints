import MRField.PrimeFamily
import MRChecks.Density

/-!
# Choosing a common lifting window on the conductor experiments

Only the number of distinct obstruction lengths matters. A length
which occurs many times still spoils at most one window.
-/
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


open MRChecks.Windows Finset

namespace Uniform
variable {Ω : Type} [Fintype Ω] {P : Ω → Prop}

theorem split_event (hd : Dense ε P) (Q : Ω → Prop) :
    Dense (ε/2) (fun z => P z ∧ Q z) ∨ Dense (ε/2) (fun z => P z ∧ ¬Q z) := by
  let u (z : Ω) := P z ∧ Q z
  let v (z : Ω) := P z ∧ ¬Q z
  change Dense (ε/2) u ∨ Dense (ε/2) v
  unfold Dense at *
  have hh : (Nat.card {z // P z} : ℝ) =
      (Nat.card {z // u z} : ℝ) + (Nat.card {z // v z} : ℝ) := by
    rw [← count_true,← count_true,← count_true]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    by_cases hp : P z <;> by_cases hq : Q z <;> simp [u,v,hp,hq]
  rw [hh] at hd
  by_contra! h
  linarith only [hd,h.1,h.2]

theorem window (hd : Dense ε P) (f : Ω → Finset ℕ) (d : ℕ)
    (hb : ∀ z, P z → (f z).card ≤ d) (colors l M : ℕ) :
    ∃ i ∈ range (2*(d+1)), Dense (ε/2) (fun z => P z ∧
      free (f z) (cut colors l M i) (MRChecks.Windows.upper colors l M (cut colors l M i))) := by
  let s : Slice d :=
    {Ω := Ω, weight := fun z => if P z then 1 else 0,
     pos := fun _ => by split <;> simp
     lengths := fun z => if P z then f z else ∅
     bound := fun z => by split; exact hb z (by assumption); simp}
  let lo := cut colors l M
  let hi := fun i => MRChecks.Windows.upper colors l M (lo i)
  have h : ε * Nat.card Ω < MRChecks.Windows.mass s := by
    rw [Dense,← count_true] at hd
    exact hd
  have he (i : ℕ) : MRChecks.Windows.kept s (lo i) (hi i) =
      (Nat.card {z // P z ∧ free (f z) (lo i) (hi i)}:ℝ) := by
    rw [← count_true]
    change (∑ z, if free (if P z then f z else ∅) (lo i) (hi i) then
      (if P z then (1:ℝ) else 0) else 0) = _
    refine sum_congr rfl fun z _ => ?_
    by_cases hp : P z <;> simp [hp]
  by_contra! ho
  have hu := MRChecks.Windows.coverage s lo hi (separated colors l M)
  have hh (i : ℕ) (h : i ∈ range (2*(d+1))) :
      MRChecks.Windows.kept s (lo i) (hi i) ≤ ε/2 * Nat.card Ω := by
    rw [he]
    exact le_of_not_gt (ho i h)
  have ht := hu.trans (sum_le_sum hh)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at ht
  have := mul_lt_mul_of_pos_left h (by positivity : 0 < (d:ℝ)+1)
  linarith

end Uniform
end Sampling
end MRField
#print axioms MRField.Sampling.Uniform.window
