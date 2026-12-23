/-
Derived from OAI/NumberTheory/RankCircuits/Analytic/Zeta/Euler.lean
at OpenAI math 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
Modified to count each prime ideal with its own residue degree and
use the fundamental identity in place of a common inertia degree.
See OpenAI-LICENSE.txt and OpenAI-SOURCE.txt.
-/
module

public import MRField.ZetaMellin
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Pr
public import OAI.NumberTheory.RankCircuits.Analytic.DirSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Euler evaluation of the real moments. -/

@[expose] public section

noncomputable section

namespace MRField.ZetaPrime

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta


open DirSeries PNT NumberField Real
open scoped ENNReal

variable (K : Type*) [Field K] [NumberField K]

instance overFintype (p : Nat.Primes) : Fintype (Over K p) :=
  (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 K) (bp p)).fintype

def degree {p : Nat.Primes} (j : Over K p) := j.val.inertiaDeg ℤ

lemma degree_pos {p : Nat.Primes} (j : Over K p) : 0 < degree K j := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  exact Ideal.inertiaDeg_pos ..

lemma norm_over {p : Nat.Primes} (j : Over K p) : Ideal.absNorm j.val = p.val ^ degree K j := by
  have : j.val.LiesOver (Ideal.span {(p.val : ℤ)}) := j.property.2
  exact (Ideal.pow_inertiaDeg p.val j.val).symm

def contribution (f l : ℕ) : ℝ := if f ∣ l then f else 0

def coeff (q : PP) : ℝ :=
  ∑ j : Over K q.p, contribution (degree K j) q.k

def von (q : PP) := coeff K q * logp q.p
def lc (q : PP) := coeff K q / q.k

def logits := total (fun q ↦ (lc K q : ℂ))
def pitch := total (fun q ↦ (von K q : ℂ))

lemma coeff_nonneg (q : PP) : 0 ≤ coeff K q := by
  apply Finset.sum_nonneg
  intro j hj
  unfold contribution
  split <;> positivity
lemma von_nonneg (q : PP) : 0 ≤ von K q := mul_nonneg (coeff_nonneg K q) (logp_pos _).le
lemma lc_nonneg (q : PP) : 0 ≤ lc K q := div_nonneg (coeff_nonneg K q) (by positivity)

lemma diff_lc :
    DirSeries.diff (fun q ↦ (lc K q : ℂ)) = fun q ↦ (von K q : ℂ) := by
  funext q
  rw [DirSeries.diff, ← Complex.ofReal_mul]
  congr 1
  cash [q.k_pos] unfold [von, lc, PP.y]

variable {σ : ℝ}

lemma coeff_le (q : PP) : coeff K q ≤ d K := by
  let : AddMonoid.FG (𝓞 K) := AddMonoid.fg_of_addGroup_fg
  have h := Ideal.sum_ramification_inertia_eq_finrank (bp q.p) (𝓞 K)
  rw [NumberField.RingOfIntegers.rank] at h
  rw [d,← h,Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  change contribution (degree K j) q.k ≤ ((j.val.ramificationIdx ℤ * j.val.inertiaDeg ℤ : ℕ) : ℝ)
  unfold contribution
  split
  · exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos ..))
  exact Nat.cast_nonneg _

lemma abs_lc (hs : 1 < σ) : Abs (fun q ↦ (lc K q : ℂ)) σ :=
  abs_of_bound hs _ (d_pos K).le fun q ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (lc_nonneg K q)]
    cash [q.k_pos, coeff_nonneg K q, coeff_le K q] unfold [lc]

lemma abs_von (hs : 1 < σ) : Abs (fun q ↦ (von K q : ℂ)) σ := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [← diff_lc]
  exact (abs_lc K hτ).diff hτ'

lemma deriv_logits {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (logits K) (-pitch K s) s := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [pitch, ← diff_lc]
  exact (abs_lc K hτ).hasDerivAt hτ'

lemma sum_real_logits (hs : 1 < σ) :
    HasSum (fun q ↦ lc K q * exp (-σ * q.y)) (logits K σ).re ∧
      ((logits K σ).re : ℂ) = logits K σ := by
  have hσ : 1 < (σ : ℂ).re := hs
  have h : HasSum (fun q ↦ ((lc K q * exp (-σ * q.y) : ℝ) : ℂ)) (logits K σ) := by
    push_cast
    exact (abs_lc K hσ).hasSum
  have hr := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at hr
  exact ⟨hr, (Complex.hasSum_ofReal.mpr hr).unique h⟩

lemma logits_anti {τ : ℝ} (hs : 1 < σ) (hle : σ ≤ τ) :
    (logits K τ).re ≤ (logits K σ).re := by
  refine hasSum_le (fun q ↦ ?_) (sum_real_logits K (hs.trans_le hle)).1 (sum_real_logits K hs).1
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by cash [q.y_pos])) (lc_nonneg K q)

private def weight (σ : ℝ) (p : Nat.Primes) (f : ℕ) := exp (-σ * (f * logp p))

private lemma weight_lt (hs : 1 < σ) (p : Nat.Primes) {f : ℕ} (hf : 0 < f) :
    weight σ p f < 1 :=
  exp_lt_one_iff.mpr (by cash [logp_pos p])

private lemma atom_logits (hs : 1 < σ) (p : Nat.Primes) {f : ℕ} (hf : 0 < f) :
    HasSum (fun n : ℕ+ ↦ contribution f n.val / (n.val:ℝ) * exp (-σ * PP.y (p,n)))
      (-log (1-weight σ p f)) := by
  let i (n : ℕ) : ℕ+ := ⟨f * (n+1), by positivity⟩
  have hi : Function.Injective i := by
    intro n m h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hf (congrArg Subtype.val h))
  simp only [contribution, PP.y, PP.p, PP.k]
  apply (hi.hasSum_iff (fun x hx ↦ ?_)).mp
  · have hlt : |weight σ p f| < 1 := by
      rw [weight, abs_of_pos (exp_pos _)]
      exact weight_lt hs p hf
    refine (hasSum_pow_div_log_of_abs_lt_one hlt).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply]
    simp [i, weight, ← exp_nat_mul]
    field_simp
  · rw [ite_eq_right, zero_div, zero_mul]
    rintro ⟨(_|n), h⟩
    · simp at h
    · exact hx ⟨n, Subtype.ext h.symm⟩

private lemma prime_logits (hs : 1 < σ) (p : Nat.Primes) :
    HasSum (fun n : ℕ+ ↦ lc K (p,n) * exp (-σ * PP.y (p,n)))
      (∑' j : Over K p, -log (1-weight σ p (degree K j))) := by
  rw [tsum_fintype]
  simp only [lc,coeff,PP.p,PP.k,Finset.sum_div,Finset.sum_mul]
  exact hasSum_sum (f := fun (j : Over K p) (n : ℕ+) =>
    contribution (degree K j) n.val / (n.val : ℝ) * exp (-σ * PP.y (p,n)))
    (a := fun j => -log (1-weight σ p (degree K j))) (s := Finset.univ)
    (fun j _ => atom_logits hs p (degree_pos K j))

private lemma pr_logits (hs : 1 < σ) :
    HasSum (fun i : Pr K ↦ -log (1-weight σ i.1 (degree K i.2))) (logits K σ).re := by
  have h : HasSum (fun p ↦ ∑' j : Over K p, -log (1-weight σ p (degree K j))) (logits K σ).re :=
    (sum_real_logits K hs).1.prod_fiberwise fun p ↦ prime_logits K hs p
  have hsum : Summable (fun i : Pr K ↦ -log (1-weight σ i.1 (degree K i.2))) := by
    refine (summable_sigma_of_nonneg (fun i ↦ ?_)).mpr
      ⟨fun _ ↦ summable_of_hasFiniteSupport (Set.toFinite _), h.summable⟩
    exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (weight_lt hs i.1 (degree_pos K i.2)).le)
      (sub_le_self _ (exp_pos _).le))
  rw [← h.tsum_eq, ← hsum.tsum_sigma]
  exact hsum.hasSum

variable [NumberField.IsTotallyComplex K]

attribute [local instance] iiCancel

lemma moment_form (hs : 1 < σ) :
    moment K σ = ENNReal.ofReal (infFactor K σ * exp (logits K σ).re) := by
  have hs' := lt_trans zero_lt_one hs
  rw [moment_mellin K hs', ENNReal.ofReal_mul (infFactor_pos K hs').le]
  have nz (i : II K) : (Ideal.absNorm i.val : ℝ) ≠ 0 := by
    rw [Ne, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff]
    exact mem_nonZeroDivisors_iff_ne_zero.mp i.property
  let χ : II K →* ℝ≥0∞ := {
    toFun i := ep (-σ * log (Ideal.absNorm i.val))
    map_one' := by simp [ep]
    map_mul' i j := by
      rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, log_mul (nz i) (nz j), mul_add, ep_add]
  }
  congr 1
  apply ((factorization K).euler χ).unique
  have h := (pr_logits K hs).rexp
  unfold HasProd at *
  refine ((ENNReal.continuous_ofReal.tendsto _).comp h).congr' ?_
  filter_upwards with s
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hw : χ ((factorization K).g i) = ENNReal.ofReal (weight σ i.1 (degree K i.2)) := by
    change ep (-σ * log (Ideal.absNorm i.2.val)) = _
    rw [norm_over K, Nat.cast_pow, log_pow]
    rfl
  have hl := weight_lt hs i.1 (degree_pos K i.2)
  have hp : 0 ≤ weight σ i.1 (degree K i.2) := (exp_pos _).le
  have hg := hasSum_geometric_of_lt_one hp hl
  rw [exp_neg, exp_log (sub_pos.mpr hl), ← hg.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hp _) hg.summable]
  simp_rw [hw, ENNReal.ofReal_pow hp]

end MRField.ZetaPrime
