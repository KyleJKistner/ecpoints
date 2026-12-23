import MRChecks.Exposure

/-!
# A tail bound uniform in the duration of a prime exposure

Each experiment represents one fixed initial history. The mixture can
combine the primal and dual experiments, including differing balanced
orders. No bound on the number of initial histories is required.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Tight
open Finset MRChecks.Exposure MRChecks.Drift

structure Constants where
  C : ℝ
  q : ℝ
  K : ℝ
  L : ℕ
  d : ℕ
  pc : 0 ≤ C
  pk : 0 ≤ K
  pq : 0 ≤ q
  decay : q < 1

variable (c : Constants)

def budget := envelope c.C c.K c.q c.L c.d

theorem positive : 0 ≤ budget c := nonneg c.pc c.decay c.pk _ _

structure Run where
  Ω : Type
  [f : Fintype Ω]
  [eq : DecidableEq Ω]
  H : Type
  dimension : H → ℕ
  top : H
  bounded : dimension top < c.d
  sub : H → Finset H
  desc : ∀ U, ∀ V ∈ sub U, dimension V < dimension U
  card : ∀ U, (sub U).card ≤ c.L
  n : ℕ
  a : H → ℕ → ℝ
  pa : ∀ U t, 0 ≤ a U t
  intervals : ∀ U j, j ≤ n → ∀ i ≤ j, (∏ t ∈ Ico i j, a U t) ≤ c.C * c.q^(j-i)
  w : Ω → ℝ
  pw : ∀ x, 0 ≤ w x
  normalized : (∑ x, w x) ≤ 1
  z : H → ℕ → Ω → ℝ
  pz : ∀ U i x, 0 ≤ z U i x
  start : ∀ U x, z U 0 x ≤ c.K
  steps : ∀ U i, i < n → Transition w (z U i) (z U (i+1)) (a U i) c.K (sub U)
    (fun V => z V i)

attribute [instance] Run.f Run.eq
variable (T : Run c)

theorem expectation :
    total univ T.w (T.z T.top T.n) ≤ budget c := by
  let X := fun U i => total univ T.w (T.z U i)
  have start (U) : X U 0 ≤ c.K := by
    have r := sum_le_sum (s := univ) fun x _ =>
      mul_le_mul_of_nonneg_left (T.start U x) (T.pw x)
    rw [← sum_mul] at r
    exact r.trans (mul_le_of_le_one_left c.pk T.normalized)
  have steps (U) (i : ℕ) (hi : i < T.n) : X U (i+1) ≤ T.a U i * X U i +
      c.K * (1 + ∑ V ∈ T.sub U, X V i) :=
    Exposure.conditional T.pw (T.pz U i) (fun V => T.pz V i) (T.pa U i) c.pk
      T.normalized (T.steps U i hi)
  exact uniform T.dimension T.sub T.a X c.pc c.pq c.decay c.pk T.pa T.desc T.card
    T.intervals start steps c.d T.top T.bounded T.n le_rfl

/-- A cutoff b suffices whenever the last unkilled moment on the
large-dimension event dominates b+1. In particular 2^r works for r≥b. -/
theorem tail (b : ℕ) (large : Finset T.Ω)
    (mark : ∀ x ∈ large, (b:ℝ)+1 ≤ T.z T.top T.n x) :
    (∑ x ∈ large, T.w x) * ((b:ℝ)+1) ≤ budget c := by
  rw [sum_mul]
  apply le_trans _ (expectation c T)
  apply le_trans (sum_le_sum (s := large) (fun x h =>
    mul_le_mul_of_nonneg_left (mark x h) (T.pw x)))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
    mul_nonneg (T.pw x) (T.pz _ _ x)

theorem enough {r b : ℕ} (h : b ≤ r) : (b:ℝ)+1 ≤ 2^r := by
  have u : b+1 ≤ (2:ℕ)^r := Nat.succ_le_of_lt (h.trans_lt (Nat.lt_two_pow_self))
  exact_mod_cast u

structure Mixture (b : ℕ) where
  I : Type
  [finite : Fintype I]
  w : I → ℝ
  pos : ∀ i, 0 ≤ w i
  norm : (∑ i, w i) ≤ 2
  run : I → Run c
  large : ∀ i, Finset (run i).Ω
  mark : ∀ i, ∀ x ∈ large i, (b:ℝ)+1 ≤ (run i).z (run i).top (run i).n x

attribute [instance] Mixture.finite
variable {b : ℕ} (D : Mixture c b)

def charge := ∑ i, D.w i * ∑ x ∈ D.large i, (D.run i).w x

theorem uniform_tail : charge c D * ((b:ℝ)+1) ≤ 2 * budget c := by
  rw [charge,sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right D.norm (positive c))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (tail c (D.run i) b (D.large i) (D.mark i)) (D.pos i)

end MRChecks.Tight
#print axioms MRChecks.Tight.uniform_tail
