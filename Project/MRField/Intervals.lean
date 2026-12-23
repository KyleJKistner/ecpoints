import MRField.Shaped

/-!
# Short intervals for the prime norm

Small norms are kept fixed. The bin endpoints are chosen independently
of the support, so that rounding respects changes of primes within a bin.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Primes
open Finset Real Prime.PIT
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  {n : ℕ} {S D : Finset (FinPlace K)}

open Euler Ray

namespace Cells
variable {U X : ℝ} {i j : ℕ}

def endpt (U : ℝ) (i j : ℕ) := U * (1 + width i)^j

theorem step (U : ℝ) (i j : ℕ) :
    endpt U i (j+1) = (1 + width i) * endpt U i j := by
  unfold endpt
  rw [pow_succ]
  ring

theorem grows (hu : 0 < U) : StrictMono (endpt U i) :=
  fun _ _ h => mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (width_base i) h) hu

theorem find (hu : 0 < U) (i : ℕ) (x : ℝ) : ∃ j, x ≤ endpt U i (j+1) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (width_base i)
  obtain ⟨j,hj⟩ := (ht.eventually (eventually_ge_atTop (x/U))).exists
  exact ⟨j,((div_le_iff₀' hu).mp hj).trans ((grows hu (i := i)).monotone (Nat.le_succ _))⟩

def bin (U : ℝ) (i : ℕ) (x : ℝ) :=
  if h : 0 < U then Nat.find (find h i x) else 0

theorem bounds (hu : 0 < U) (i : ℕ) {x : ℝ} (hx : U < x) :
    endpt U i (bin U i x) < x ∧ x ≤ endpt U i (bin U i x+1) := by
  rw [bin,dite_eq_left hu]
  refine ⟨?_,Nat.find_spec (find hu i x)⟩
  cases he : Nat.find (find hu i x) with
  | zero => simpa [endpt] using hx
  | succ j =>
    exact lt_of_not_ge (Nat.find_min (find hu i x) (by rw [he]; exact Nat.lt_succ_self j))

theorem bin_iff (hu : 0 < U) {x : ℝ} :
    (U < x ∧ bin U i x = j) ↔ endpt U i j < x ∧ x ≤ endpt U i (j+1) := by
  constructor
  · rintro ⟨h,rfl⟩
    exact bounds hu _ h
  · rintro ⟨h₁,h₂⟩
    have h₀ : U ≤ endpt U i j := by
      simpa [endpt] using (grows hu (i := i)).monotone (Nat.zero_le j)
    have hx : U < x := h₀.trans_lt h₁
    obtain ⟨h₃,h₄⟩ := bounds hu i hx
    have e := (grows hu).lt_iff_lt.mp (h₁.trans_le h₄)
    have e' := (grows hu).lt_iff_lt.mp (h₃.trans_le h₂)
    exact ⟨hx,by omega⟩

def charge (U : ℝ) (i : ℕ) (v : FinPlace K) :=
  if U < q v then endpt U i (bin U i (q v)+1) else q v

theorem amount (hu : 0 < U) (i : ℕ) (v : FinPlace K) :
    q v ≤ charge U i v ∧ charge U i v ≤ (1 + width i)*q v := by
  rw [charge]
  split
  · rename_i h
    obtain ⟨hl,hr⟩ := bounds hu i h
    refine ⟨hr,?_⟩
    rw [step]
    exact mul_le_mul_of_nonneg_left hl.le (zero_lt_one.trans (width_base i)).le
  · exact ⟨le_rfl, le_mul_of_one_le_left (zero_lt_one.trans (large _)).le (width_base i).le⟩

theorem rounded (hu : 0 < U) (s : Finset (FinPlace K)) (hi : (1+width i)^s.card ≤ 2)
    (hx : val q s ≤ X) : val (charge U i) s ≤ 2*X := by
  apply le_trans (b := ∏ v ∈ s, (1+width i)*q v)
  · exact prod_le_prod₀ (fun _ _ => ((zero_lt_one.trans (large _)).le.trans (amount hu _ _).1))
      (fun _ _ => (amount hu _ _).2)
  rw [prod_mul_distrib,prod_const]
  exact mul_le_mul hi hx (prod_nonneg (fun _ _ => (zero_lt_one.trans (large _)).le)) (by norm_num)

theorem separated (hu : 0 < U) (hu' : 1 ≤ width i * U) (s : Finset (FinPlace K))
    (hc : ¬ PairEvent (near (width i)) s) :
    Set.InjOn (fun v => bin U i (q v)) {v ∈ s | U < q v} := by
  have imp (v w : FinPlace K) (hv : v ∈ s) (hv' : U < q v) (hw : w ∈ s) (hw' : U < q w)
      (he : bin U i (q v) = bin U i (q w)) (hle : q v ≤ q w) : v = w := by
    by_contra hne
    have h₁ := (bounds hu i hw').2
    rw [← he,step] at h₁
    exact hc ⟨v,hv,w,mem_erase.mpr ⟨Ne.symm hne,hw⟩,hu'.trans
      (mul_le_mul_of_nonneg_left hv'.le (width_pos _).le),hle,h₁.trans
      (mul_le_mul_of_nonneg_left (bounds hu i hv').1.le (zero_lt_one.trans (width_base _)).le)⟩
  intro v hv w hw he
  rcases le_total (q v) (q w) with h|h
  · exact imp v w hv.1 hv.2 hw.1 hw.2 he h
  · exact (imp w v hw.1 hw.2 hv.1 hv.2 he.symm h).symm

end Cells
end Primes
end MRField
#print axioms MRField.Primes.Cells.separated
