import MRField.SlotLaw
import MRField.UniformChoice

/-!
# A pointed experiment for a general finite history

In a single trial the prime, its prolongation and the generator of
the cyclic Frobenius group are used in every projection.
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


abbrev Trial (L : IntermediateField ℚ ℂ) [NumberField L] (G : Type)
    (N : ℕ) (R : Finset Nat.Primes) (u z : ℝ) :=
  Σ r : ↥(segment R u z), ↥(ones L r.val) × G × (ZMod N)ˣ

def traceOf (q : GK L →* G) (a : Avoid L R) (s : Trial L G N R u z) : G :=
  rotate s.2.2.2 (read q (a _ (mem_segment.mp s.1.prop).2.2) s.2.1 s.2.2.1)

def rate (N : ℕ) [NeZero N] : ℝ := (Fintype.card (ZMod N)ˣ : ℝ)⁻¹

theorem rate_pos : 0 < rate N := by
  unfold rate
  positivity

theorem joint_total (q : GK L →* G) (a : Avoid L R) (f : G → ℝ) :
    observations q N f R u z =
      rate N * ∑ s : Trial L G N R u z, f (traceOf q a s) := by
  rw [observations,← sum_attach (segment R u z),attach_eq_univ,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [row,dite_eq_left (a _ (mem_segment.mp r.prop).2.2)]
  simp_rw [Fintype.sum_prod_type,mul_sum,randomize,div_eq_mul_inv,rate,traceOf]
  simp only [mul_comm,mul_sum]

theorem joint_law (hq : IsLocallyConstant q) (sur : Function.Surjective q)
    (hexp : ∀ g : G, g ^ N = 1) (hg : (Fintype.card G : ℝ) ≤ W^i)
    {M : IntermediateField ℚ ℂ} [NumberField M] (hm : Corresponds q ⊥ M)
    (a : Avoid M R) (hr : primeCost R ≤ W^i) (hr' : (R.card : ℝ) ≤ W^i)
    (hy : edge H (i/J) ≤ Y) (est : Estimate L N H W J i) :
    Law (traceOf q (a.below hm.1) :
      Trial L G N R (log Y) (log ((1+width i)*Y)) → G) Y (width i) (rate N) := by
  intro B hB f hf
  have hh := est Y hy G q hq sur hexp hg M hm R a hr hr' B hB f hf
  simp only [sample,joint_total q (a.below hm.1)] at hh
  have hcount := aggregate_count (traceOf q (a.below hm.1) :
    Trial L G N R (log Y) (log ((1+width i)*Y)) → G) B
  unfold aggregate at hcount
  rw [hcount] at hh
  have hp := rate_pos (N := N)
  refine ⟨hh.1,pos_of_mul_pos_right hh.2.1 hp.le,?_⟩
  rw [mul_div_mul_left _ _ hp.ne'] at hh
  exact hh.2.2

end Sites
end MRField
#print axioms MRField.Sites.joint_law
