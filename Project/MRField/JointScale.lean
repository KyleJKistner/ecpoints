import MRField.PointedSlot
import MRField.SlotScale

/-!
# Larger histories and a common exponent

An exponentially large history is permitted, with exponentially many
exceptional primes. Both bounds are uniform in the interval and the
history, for each fixed exponential base and fixed exponent.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sites
open Local Prime.PIT Place Primes Finset Ray
variable {K : Type} [Field K] [NumberField K]
  {L : IntermediateField ℚ ℂ} [NumberField L] [Algebra K L] [IsGalois K L]
  {v : FinPlace K} {r : Nat.Primes} {w : FinPlace L}

open Symbols Frobenius CyclicTests Real
open OAI.NumberTheory.RankCircuits.PNT
variable {I : Type} [Fintype I] {m n : ℕ} [NeZero m] [NeZero n]
  {ζ : L} {S : Finset (FinPlace K)} {t : I → FinPlace K} {α : I → Kˣ}
  {R : Finset Nat.Primes} {u z Y δ : ℝ}

open Primes.Cells Euler
variable {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {H W U : ℝ} {i j J : ℕ} {q : GK L →* G}
  {A : Type} {c : Atom K m → A} {b : A}


open Sampling
variable {X D : ℝ} {B x : ℕ}

def Budget (L : IntermediateField ℚ ℂ) [NumberField L] (N : ℕ) [NeZero N]
    (U X D : ℝ) (i : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (q : GK L →* G),
    IsLocallyConstant q → Function.Surjective q → (∀ g : G, g ^ N = 1) →
    (Fintype.card G : ℝ) ≤ D^i →
    ∀ (M : IntermediateField ℚ ℂ) [NumberField M], Corresponds q ⊥ M →
    ∀ (R : Finset Nat.Primes), Avoid M R → (R.card : ℝ) ≤ D^i →
    (∀ r ∈ R, (r.val : ℝ) ≤ max U (2*X)) →
    ∀ (j : ℕ) (a : Avoid L R),
      Law (traceOf q a : Trials L G N R U i j → G) (endpt U i j) (width i) (rate N)

theorem large_budget (hh : 2 ≤ H) (_hj : 0 < J) (hB : 0 < B)
    (hd : 2 ≤ D) (he : Wide L N H J) :
    ∀ᶠ x : ℕ in atTop, Budget L N (threshold H (steps H B x) J) x D (steps H B x) := by
  let F := max D (4 * log H)
  have hf : 2 ≤ F := hd.trans (le_max_left _ _)
  have hf₁ := one_lt_two.trans_le hf
  have hf₀ := zero_lt_one.trans hf₁
  have hf₃ : F ≤ F^3 := le_self_pow₀ hf₁.le (by decide)
  have hE := he (F^3) (hf.trans hf₃)
  have hg := growing hh hB
  have hl := one_lt_two.trans_le hh
  filter_upwards [hg.eventually hE,hg.eventually (eventually_ge_atTop 1),
    hg.eventually ((edge_unbounded hl).eventually (eventually_ge_atTop (2*(B:ℝ))))] with x he' hi hc
  let i := steps H B x
  let U := threshold H i J
  have hq : 2 * (x:ℝ) ≤ edge H (i+2) :=
    scaled_cap hh hB (hc.trans ((edge_strict hl).monotone (Nat.le_succ i))) rfl
  have hu : U ≤ edge H (i+2) :=
    (edge_strict hl).monotone ((Nat.div_le_self i J).trans (Nat.le_add_right i 2))
  have hd' : D^i ≤ F^i := pow_le_pow_left₀ (by linarith) (le_max_left ..) _
  have hF : F^i ≤ (F^3)^i := pow_le_pow_left₀ hf₀.le hf₃ _
  intro G _ _ q hq' hs he hg M _ hm R hR hr hs' j a
  have h₁ : primeCost R ≤ (F^3)^i := by
    refine (count_cost hh (fun r h => (hs' r h).trans (max_le hu hq))).trans ?_
    have hl' : 0 ≤ 4 * log H := mul_nonneg (by norm_num) (log_nonneg hl.le)
    have hb : 4 * log H ≤ F^i := (le_max_right _ _).trans (le_self_pow₀ hf₁.le (by omega))
    have hx : (2:ℝ)^i ≤ F^i := pow_le_pow_left₀ (by norm_num) hf _
    calc
      _ ≤ F^i * (F^i * F^i) := by gcongr; exact hr.trans hd'
      _ = _ := by rw [← pow_mul,mul_comm 3,pow_mul]; ring
  have hp : 0 < U := zero_lt_one.trans_le (hl.le.trans (edge_ge hl.le _))
  exact pointed_law hq' hs he ((hg.trans hd').trans hF) hm hR h₁
    ((hr.trans hd').trans hF) hp le_rfl he' j

end Sites
end MRField
#print axioms MRField.Sites.large_budget
