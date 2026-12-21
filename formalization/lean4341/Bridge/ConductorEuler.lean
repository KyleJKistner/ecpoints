import Bridge.ConductorConvolution
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Multiplicative Dirichlet inversion and Euler-tail asymptotics for `D_sum G S`

Discharges the Euler-tail factorization, absolute convergence `Summable (|g n| / n)`, and
strict positivity `0 < ∑' n, if 1 ≤ n then g n / n else 0` needed by
`Bridge.ConductorConvolution.hasLogPowerAsymptotic_D_sum_of_factorization`:

1. **Multiplicativity & Dirichlet ring (`IsMult`, `dirichletInv`):**
   - `isMult_sqfreeMult`, `isMult_dirichletConv`, `isMult_listDirichletConv`,
     `dirichletConv_assoc`, `dirichletInv`, `dirichletConv_dirichletInv_right`,
     `isMult_dirichletInv`.
   - Prime-level matching: if `a C` matches `φ(|C|) · 1_{|C| ∣ q - 1}` at primes `q ∉ S`,
     then `g := dirichletConv (sqfreeMult (localWeight G S)) (dirichletInv F)` is multiplicative,
     satisfies `sqfreeMult (localWeight G S) = dirichletConv F g`, and vanishes at all primes
     `q ∉ S` (`g q = 0`).
2. **Euler-tail convergence (`summable_abs_div_of_isMult_euler`):**
   Any multiplicative `g` vanishing at primes outside a finite set `S_bad` with `O(q⁻²)`
   prime-power tails satisfies `Summable (fun n => |g n| / n)`.
3. **Finite Euler product & strict positivity (`tsum_div_pos_of_isMult_euler_pos`):**
   If in addition every local Euler factor `∑' e, g (q ^ e) / q ^ e > 0`, then
   `0 < ∑' n, if 1 ≤ n then g n / n else 0`.
4. **Application (`hasLogPowerAsymptotic_D_sum_of_local_euler`):**
   Direct plug-in to `hasLogPowerAsymptotic_D_sum_of_factorization` proving
   `HasLogPowerAsymptotic (D_sum G S) (tau G - 1) c`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology
open scoped Classical

/-! ## 1. Multiplicative arithmetic functions and Dirichlet inversion -/

/-- A real arithmetic function `f : ℕ → ℝ` is multiplicative if `f 0 = 0`, `f 1 = 1`,
and `f (m * n) = f m * f n` for coprime `m, n`. -/
structure IsMult (f : ℕ → ℝ) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  mul : ∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n

/-- Dirichlet identity `1_{n = 1}`. -/
def dirichletOne (n : ℕ) : ℝ := if n = 1 then 1 else 0

theorem isMult_dirichletOne : IsMult dirichletOne where
  zero := by simp [dirichletOne]
  one := by simp [dirichletOne]
  mul m n _ := by
    simp only [dirichletOne]
    by_cases hm : m = 1 <;> by_cases hn : n = 1
    · simp [hm, hn]
    · simp [hm, hn]
    · simp [hm, hn]
    · have hmn : m * n ≠ 1 := fun h => hm (mul_eq_one.mp h).1
      simp [hm, hn, hmn]

private lemma gcd_mul_eq_of_coprime {d m n : ℕ} (hcop : Nat.Coprime m n) (hd : d ∣ m * n) :
    Nat.gcd d m * Nat.gcd d n = d := by
  by_cases hd0 : d = 0
  · subst hd0
    rcases mul_eq_zero.mp (zero_dvd_iff.mp hd) with rfl | rfl <;> simp
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hgm_pos : 0 < Nat.gcd d m := Nat.gcd_pos_of_pos_left m hd_pos
  have hcg : Nat.Coprime (Nat.gcd d m) (Nat.gcd d n) :=
    hcop.coprime_dvd_left (Nat.gcd_dvd_right d m) |>.coprime_dvd_right (Nat.gcd_dvd_right d n)
  apply Nat.dvd_antisymm
  · exact hcg.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d m) (Nat.gcd_dvd_left d n)
  · have hcop_left : Nat.Coprime (d / Nat.gcd d m) (m / Nat.gcd d m) :=
      Nat.coprime_div_gcd_div_gcd hgm_pos
    have hmul_dvd : (d / Nat.gcd d m) ∣ (m / Nat.gcd d m) * n := by
      have hEq : Nat.gcd d m * (d / Nat.gcd d m) ∣ Nat.gcd d m * ((m / Nat.gcd d m) * n) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d m), ← mul_assoc,
            Nat.mul_div_cancel' (Nat.gcd_dvd_right d m)]
        exact hd
      exact (Nat.mul_dvd_mul_iff_left hgm_pos).mp hEq
    have hdvd_n : d / Nat.gcd d m ∣ n := hcop_left.dvd_of_dvd_mul_left hmul_dvd
    have h2 : d / Nat.gcd d m ∣ Nat.gcd d n :=
      Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d m)) hdvd_n
    calc d = Nat.gcd d m * (d / Nat.gcd d m) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d m)).symm
      _ ∣ Nat.gcd d m * Nat.gcd d n := mul_dvd_mul_left _ h2

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private lemma prod_le_prod_of_subset_one_le_real {ι : Type*} {s t : Finset ι} (hst : s ⊆ t)
    {f : ι → ℝ} (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  have hsplit : ∏ i ∈ t, f i = (∏ i ∈ t \ s, f i) * ∏ i ∈ s, f i :=
    (Finset.prod_sdiff hst).symm
  rw [hsplit]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i := by
    have h := prod_le_prod_real (t \ s) (f := fun _ => (1 : ℝ)) (g := f)
      (fun _ _ => zero_le_one) (fun i hi => hf i (Finset.mem_sdiff.mp hi).1)
    simpa only [Finset.prod_const_one] using h
  have h2 : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi => by linarith [hf i (hst hi)]
  nlinarith

theorem dirichletConv_one_right (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    dirichletConv f dirichletOne n = f n := by
  unfold dirichletConv dirichletOne
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  rw [Finset.sum_eq_single n]
  · simp [Nat.div_self (by omega : 0 < n)]
  · intro d hd hdn
    have hdiv := (Nat.mem_divisors.mp hd).1
    have hq_ne : n / d ≠ 1 := by
      intro hq
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdiv
      rw [hq, mul_one] at hmul
      exact hdn hmul
    simp [hq_ne]
  · intro h; exact absurd hmem h

theorem dirichletConv_one_left (f : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    dirichletConv dirichletOne f n = f n := by
  rw [dirichletConv_comm, dirichletConv_one_right f hn]

/-- Associativity of Dirichlet convolution. -/
theorem dirichletConv_assoc (f g h : ℕ → ℝ) (n : ℕ) :
    dirichletConv (dirichletConv f g) h n = dirichletConv f (dirichletConv g h) n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [dirichletConv]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  unfold dirichletConv
  -- Rewrite both sides as sums over triples `(a, b, c)` with `a * b * c = n`.
  let T : Finset (ℕ × ℕ × ℕ) :=
    (n.divisors ×ˢ (n.divisors ×ˢ n.divisors)).filter (fun t => t.1 * t.2.1 * t.2.2 = n)
  have hLHS :
      (∑ d ∈ n.divisors, (∑ a ∈ d.divisors, f a * g (d / a)) * h (n / d)) =
        ∑ t ∈ T, f t.1 * g t.2.1 * h t.2.2 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => (p.2, p.1 / p.2, n / p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      obtain ⟨⟨hdn, _⟩, ⟨had, hd0⟩⟩ := hp
      have ha_dvd : p.2 ∣ n := had.trans hdn
      have hb_dvd : p.1 / p.2 ∣ n := (Nat.div_dvd_of_dvd had).trans hdn
      have hc_dvd : n / p.1 ∣ n := Nat.div_dvd_of_dvd hdn
      have hprod : p.2 * (p.1 / p.2) * (n / p.1) = n := by
        rw [Nat.mul_div_cancel' had, Nat.mul_div_cancel' hdn]
      simp only [T, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨ha_dvd, hn0⟩, ⟨hb_dvd, hn0⟩, ⟨hc_dvd, hn0⟩⟩, hprod⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have ha : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hb : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg (fun x => x.2.1) heq
      have hd : p₁.1 = p₂.1 := by
        calc p₁.1 = p₁.2 * (p₁.1 / p₁.2) := (Nat.mul_div_cancel' hp₁.2.1).symm
          _ = p₂.2 * (p₂.1 / p₂.2) := by rw [hb, ha]
          _ = p₂.1 := Nat.mul_div_cancel' hp₂.2.1
      exact Sigma.ext hd (heq_of_eq ha)
    · intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at ht
      obtain ⟨⟨⟨ha_dvd, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hprod⟩ := ht
      have ha_pos : 0 < t.1 := Nat.pos_of_dvd_of_pos ha_dvd hn_pos
      have hd_dvd : t.1 * t.2.1 ∣ n := ⟨t.2.2, hprod.symm⟩
      have hd_pos : 0 < t.1 * t.2.1 := Nat.pos_of_dvd_of_pos hd_dvd hn_pos
      refine ⟨⟨t.1 * t.2.1, t.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Nat.mem_divisors]
        exact ⟨⟨hd_dvd, hn0⟩, ⟨dvd_mul_right t.1 t.2.1, hd_pos.ne'⟩⟩
      · refine Prod.ext rfl (Prod.ext (Nat.mul_div_cancel_left t.2.1 ha_pos) ?_)
        rw [← hprod, Nat.mul_div_cancel_left t.2.2 hd_pos]
    · intro _ _
      rfl
  have hRHS :
      (∑ a ∈ n.divisors, f a * ∑ b ∈ (n / a).divisors, g b * h (n / a / b)) =
        ∑ t ∈ T, f t.1 * g t.2.1 * h t.2.2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => (p.1, p.2, n / p.1 / p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      obtain ⟨⟨ha_dvd, _⟩, ⟨hb_dvd, hq0⟩⟩ := hp
      have hq_dvd : n / p.1 ∣ n := Nat.div_dvd_of_dvd ha_dvd
      have hb_n : p.2 ∣ n := hb_dvd.trans hq_dvd
      have hc_n : n / p.1 / p.2 ∣ n := (Nat.div_dvd_of_dvd hb_dvd).trans hq_dvd
      have hprod : p.1 * p.2 * (n / p.1 / p.2) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' hb_dvd, Nat.mul_div_cancel' ha_dvd]
      simp only [T, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨ha_dvd, hn0⟩, ⟨hb_n, hn0⟩, ⟨hc_n, hn0⟩⟩, hprod⟩
    · intro p₁ _ p₂ _ heq
      exact Sigma.ext (congrArg Prod.fst heq) (heq_of_eq (congrArg (fun x => x.2.1) heq))
    · intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at ht
      obtain ⟨⟨⟨ha_dvd, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hprod⟩ := ht
      have ha_pos : 0 < t.1 := Nat.pos_of_dvd_of_pos ha_dvd hn_pos
      have hq_eq : n / t.1 = t.2.1 * t.2.2 := by
        rw [← hprod, mul_assoc, Nat.mul_div_cancel_left _ ha_pos]
      have hq_pos : 0 < n / t.1 := Nat.div_pos (Nat.le_of_dvd hn_pos ha_dvd) ha_pos
      have hb_pos : 0 < t.2.1 := by
        rw [hq_eq] at hq_pos
        exact Nat.pos_of_mul_pos_right hq_pos
      refine ⟨⟨t.1, t.2.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Nat.mem_divisors]
        exact ⟨⟨ha_dvd, hn0⟩, ⟨hq_eq ▸ dvd_mul_right t.2.1 t.2.2, hq_pos.ne'⟩⟩
      · refine Prod.ext rfl (Prod.ext rfl ?_)
        rw [hq_eq, Nat.mul_div_cancel_left t.2.2 hb_pos]
    · intro _ _
      ring
  exact hLHS.trans hRHS.symm

/-- `sqfreeMult w` is multiplicative for any prime weight `w : Nat.Primes → ℝ`. -/
theorem isMult_sqfreeMult (w : Nat.Primes → ℝ) : IsMult (sqfreeMult w) where
  zero := sqfreeMult_zero w
  one := sqfreeMult_one w
  mul m n hcop := by
    by_cases hsq : Squarefree (m * n)
    · have hsqm : Squarefree m := (Nat.squarefree_mul hcop).mp hsq |>.1
      have hsqn : Squarefree n := (Nat.squarefree_mul hcop).mp hsq |>.2
      have hm0 : m ≠ 0 := hsqm.ne_zero
      have hn0 : n ≠ 0 := hsqn.ne_zero
      simp only [sqfreeMult, hsq, hsqm, hsqn, ↓reduceIte]
      have hprod_eq : ∀ (s : Finset ℕ) (hs : ∀ r ∈ s, r.Prime),
          (∏ r ∈ s.attach, w ⟨r.1, hs r.1 r.2⟩) =
            ∏ r ∈ s, if hr : r.Prime then w ⟨r, hr⟩ else 1 := by
        intro s hs
        rw [← Finset.prod_attach s (fun r => if hr : r.Prime then w ⟨r, hr⟩ else 1)]
        refine Finset.prod_congr rfl fun r _ => ?_
        simp [hs r.1 r.2]
      rw [hprod_eq _ (fun _ hr => Nat.prime_of_mem_primeFactors hr),
          hprod_eq _ (fun _ hr => Nat.prime_of_mem_primeFactors hr),
          hprod_eq _ (fun _ hr => Nat.prime_of_mem_primeFactors hr),
          Nat.primeFactors_mul hm0 hn0,
          Finset.prod_union hcop.disjoint_primeFactors]
    · have hnot : ¬ (Squarefree m ∧ Squarefree n) := fun h => hsq ((Nat.squarefree_mul hcop).mpr h)
      by_cases hsqm : Squarefree m
      · have hsqn : ¬ Squarefree n := fun hn => hnot ⟨hsqm, hn⟩
        simp [sqfreeMult, hsq, hsqm, hsqn]
      · simp [sqfreeMult, hsq, hsqm]

theorem sqfreeMult_prime (w : Nat.Primes → ℝ) (q : Nat.Primes) :
    sqfreeMult w q.val = w q := by
  have h1 := sqfreeMult_mul_prime (f := w) (q := q) (k := 1)
    (fun h => q.property.not_dvd_one h)
  simpa [sqfreeMult_one] using h1

/-- Dirichlet convolution preserves multiplicativity. -/
theorem isMult_dirichletConv {f g : ℕ → ℝ} (hf : IsMult f) (hg : IsMult g) :
    IsMult (dirichletConv f g) where
  zero := dirichletConv_zero f g
  one := by rw [dirichletConv_one, hf.one, hg.one, mul_one]
  mul m n hcop := by
    by_cases hm0 : m = 0
    · subst hm0; simp [dirichletConv]
    by_cases hn0 : n = 0
    · subst hn0; simp [dirichletConv]
    unfold dirichletConv
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero hm0 hn0⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
      have hc1 : Nat.Coprime p₁.1 p₂.2 := hcop.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1
      have hc2 : Nat.Coprime p₂.1 p₁.2 := hcop.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1
      have hd1 : p₁.1 ∣ p₂.1 := hc1.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩
      have hd2 : p₂.1 ∣ p₁.1 := hc2.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩
      have h1 : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
      have hp1_pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hp₁.1.1 (Nat.pos_of_ne_zero hm0)
      have h2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (h1 ▸ heq)
      exact Prod.ext h1 h2
    · intro d hd
      have hdn := (Nat.mem_divisors.mp hd).1
      refine ⟨(Nat.gcd d m, Nat.gcd d n), ?_, ?_⟩
      · simp only [Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨Nat.gcd_dvd_right d m, hm0⟩, ⟨Nat.gcd_dvd_right d n, hn0⟩⟩
      · exact gcd_mul_eq_of_coprime hcop hdn
    · intro p hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp
      have hcop_p : Nat.Coprime p.1 p.2 :=
        hcop.coprime_dvd_left hp.1.1 |>.coprime_dvd_right hp.2.1
      have hcop_q : Nat.Coprime (m / p.1) (n / p.2) :=
        hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hp.1.1)
          |>.coprime_dvd_right (Nat.div_dvd_of_dvd hp.2.1)
      have hdiv_eq : m * n / (p.1 * p.2) = (m / p.1) * (n / p.2) := by
        have hpos : 0 < p.1 * p.2 :=
          Nat.mul_pos (Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero hm0))
            (Nat.pos_of_dvd_of_pos hp.2.1 (Nat.pos_of_ne_zero hn0))
        have hmul : p.1 * p.2 * ((m / p.1) * (n / p.2)) = m * n := by
          calc
            p.1 * p.2 * ((m / p.1) * (n / p.2))
                = (p.1 * (m / p.1)) * (p.2 * (n / p.2)) := by ring
            _ = m * n := by rw [Nat.mul_div_cancel' hp.1.1, Nat.mul_div_cancel' hp.2.1]
        rw [← hmul, Nat.mul_div_cancel_left _ hpos]
      rw [hdiv_eq, hf.mul _ _ hcop_p, hg.mul _ _ hcop_q]
      ring

theorem dirichletConv_prime {f g : ℕ → ℝ} (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    {q : ℕ} (hq : q.Prime) :
    dirichletConv f g q = f q + g q := by
  unfold dirichletConv
  rw [hq.divisors, Finset.sum_pair hq.ne_one.symm, Nat.div_one, Nat.div_self hq.pos,
      hf1, hg1, one_mul, mul_one, add_comm]

theorem isMult_listDirichletConv :
    ∀ L : List (ℕ → ℝ), (∀ f ∈ L, IsMult f) → IsMult (listDirichletConv L)
  | [], _ => isMult_dirichletOne
  | [a], h => h a (by simp)
  | a :: b :: rest, h =>
    isMult_dirichletConv
      (isMult_listDirichletConv (b :: rest) fun f hf => h f (List.mem_cons_of_mem a hf))
      (h a (by simp))

theorem listDirichletConv_prime :
    ∀ L : List (ℕ → ℝ), (∀ f ∈ L, f 1 = 1) → ∀ {q : ℕ}, q.Prime →
      listDirichletConv L q = (L.map (fun f => f q)).sum
  | [], _, q, hq => by simp [listDirichletConv, hq.ne_one]
  | [a], _, q, _ => by simp [listDirichletConv]
  | a :: b :: rest, h, q, hq => by
    have hrest1 : listDirichletConv (b :: rest) 1 = 1 := by
      clear hq
      induction rest generalizing b with
      | nil => exact h b (by simp)
      | cons c cs ih =>
        rw [listDirichletConv, dirichletConv_one,
            ih c (fun f hf => h f (by simp at hf ⊢; tauto)), h b (by simp), mul_one]
    have h1 := dirichletConv_prime hrest1 (h a (by simp)) hq
    rw [listDirichletConv, h1, listDirichletConv_prime (b :: rest)
        (fun f hf => h f (List.mem_cons_of_mem a hf)) hq]
    simp [add_comm]

/-- Dirichlet inverse of `f : ℕ → ℝ` (assuming `f 1 = 1`), defined by strong recursion. -/
def dirichletInv (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    - ∑ d ∈ (n + 2).properDivisors.attach,
        dirichletInv f d.1 * f ((n + 2) / d.1)
termination_by n => n
decreasing_by
  exact (Nat.mem_properDivisors.mp d.2).2

theorem dirichletInv_zero (f : ℕ → ℝ) : dirichletInv f 0 = 0 := by
  simp [dirichletInv]

theorem dirichletInv_one (f : ℕ → ℝ) : dirichletInv f 1 = 1 := by
  simp [dirichletInv]

theorem dirichletConv_dirichletInv_right {f : ℕ → ℝ} (hf1 : f 1 = 1) (n : ℕ) :
    dirichletConv f (dirichletInv f) n = dirichletOne n := by
  rw [dirichletConv_comm]
  cases n with
  | zero => simp [dirichletConv, dirichletOne]
  | succ k =>
    cases k with
    | zero => simp [dirichletConv, dirichletInv, dirichletOne, hf1]
    | succ m =>
      have hm2 : m + 2 ≠ 1 := by omega
      simp only [dirichletOne, hm2, ↓reduceIte, dirichletConv]
      have hdiv : (m + 2).divisors = insert (m + 2) (m + 2).properDivisors := by
        rw [← Nat.insert_self_properDivisors (by omega : m + 2 ≠ 0)]
      have hnotmem : m + 2 ∉ (m + 2).properDivisors := by simp [Nat.mem_properDivisors]
      rw [hdiv, Finset.sum_insert hnotmem, Nat.div_self (by omega), hf1, mul_one]
      have hdef : dirichletInv f (m + 2) =
          - ∑ d ∈ (m + 2).properDivisors.attach, dirichletInv f d.1 * f ((m + 2) / d.1) := by
        conv_lhs => rw [dirichletInv]
      rw [hdef, Finset.sum_attach (m + 2).properDivisors (fun d => dirichletInv f d * f ((m + 2) / d))]
      ring

theorem dirichletInv_prime {f : ℕ → ℝ} (hf1 : f 1 = 1) {q : ℕ} (hq : q.Prime) :
    dirichletInv f q = -f q := by
  have h0 : dirichletConv f (dirichletInv f) q = 0 := by
    rw [dirichletConv_dirichletInv_right hf1]
    simp [dirichletOne, hq.ne_one]
  rw [dirichletConv_prime hf1 (dirichletInv_one f) hq] at h0
  linarith

/-- Uniqueness of right Dirichlet inverse on divisors of a fixed `N ≥ 1`. -/
lemma dirichletInv_unique_on_divisors {f g : ℕ → ℝ} (hf1 : f 1 = 1)
    {N : ℕ} (hN : 1 ≤ N)
    (hg : ∀ d : ℕ, d ∣ N → dirichletConv f g d = dirichletOne d) :
    ∀ d : ℕ, d ∣ N → g d = dirichletInv f d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hdN
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdN (by omega)
    have hdiff : dirichletConv f (fun k => g k - dirichletInv f k) d = 0 := by
      have hlin :
          dirichletConv f (fun k => g k - dirichletInv f k) d =
            dirichletConv f g d - dirichletConv f (dirichletInv f) d := by
        unfold dirichletConv
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hlin, hg d hdN, dirichletConv_dirichletInv_right hf1 d, sub_self]
    rw [dirichletConv_comm] at hdiff
    have hdiv : d.divisors = insert d d.properDivisors :=
      (Nat.insert_self_properDivisors hd_pos.ne').symm
    have hnot : d ∉ d.properDivisors := by simp [Nat.mem_properDivisors]
    unfold dirichletConv at hdiff
    rw [hdiv, Finset.sum_insert hnot, Nat.div_self hd_pos, hf1, mul_one] at hdiff
    have hrest : ∑ a ∈ d.properDivisors, (g a - dirichletInv f a) * f (d / a) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hap := Nat.mem_properDivisors.mp ha
      rw [ih a hap.2 (hap.1.trans hdN), sub_self, zero_mul]
    rw [hrest, add_zero] at hdiff
    exact sub_eq_zero.mp hdiff

/-- The Dirichlet inverse of a multiplicative function is multiplicative. -/
theorem isMult_dirichletInv {f : ℕ → ℝ} (hf : IsMult f) : IsMult (dirichletInv f) where
  zero := dirichletInv_zero f
  one := dirichletInv_one f
  mul m n hcop := by
    by_cases hm0 : m = 0
    · subst hm0; simp [dirichletInv_zero]
    by_cases hn0 : n = 0
    · subst hn0; simp [dirichletInv_zero]
    let g : ℕ → ℝ := fun d => dirichletInv f (Nat.gcd d m) * dirichletInv f (Nat.gcd d n)
    have hg_conv : ∀ d : ℕ, d ∣ m * n → dirichletConv f g d = dirichletOne d := by
      intro d hdmn
      have hd1 : d = Nat.gcd d m * Nat.gcd d n := (gcd_mul_eq_of_coprime hcop hdmn).symm
      set a := Nat.gcd d m
      set b := Nat.gcd d n
      have hcop_ab : Nat.Coprime a b :=
        hcop.coprime_dvd_left (Nat.gcd_dvd_right d m) |>.coprime_dvd_right (Nat.gcd_dvd_right d n)
      have ha0 : a ≠ 0 := by
        intro h; rw [h, zero_mul] at hd1; exact (mul_ne_zero hm0 hn0) (zero_dvd_iff.mp (hd1 ▸ hdmn))
      have hb0 : b ≠ 0 := by
        intro h; rw [h, mul_zero] at hd1; exact (mul_ne_zero hm0 hn0) (zero_dvd_iff.mp (hd1 ▸ hdmn))
      have hfactor :
          dirichletConv f g d =
            dirichletConv f (dirichletInv f) a * dirichletConv f (dirichletInv f) b := by
        unfold dirichletConv
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        symm
        refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1 * p.2) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_product, Nat.mem_divisors] at hp
          exact Nat.mem_divisors.mpr ⟨hd1.symm ▸ mul_dvd_mul hp.1.1 hp.2.1,
            hd1.symm ▸ mul_ne_zero ha0 hb0⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
          have hc1 : Nat.Coprime p₁.1 p₂.2 :=
            hcop_ab.coprime_dvd_left hp₁.1.1 |>.coprime_dvd_right hp₂.2.1
          have hc2 : Nat.Coprime p₂.1 p₁.2 :=
            hcop_ab.coprime_dvd_left hp₂.1.1 |>.coprime_dvd_right hp₁.2.1
          have h1 : p₁.1 = p₂.1 :=
            Nat.dvd_antisymm (hc1.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩)
              (hc2.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩)
          have hp1_pos : 0 < p₁.1 := Nat.pos_of_dvd_of_pos hp₁.1.1 (Nat.pos_of_ne_zero ha0)
          exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_left hp1_pos (h1 ▸ heq))
        · intro c hc
          have hcd := (Nat.mem_divisors.mp hc).1
          refine ⟨(Nat.gcd c a, Nat.gcd c b), ?_, ?_⟩
          · simp only [Finset.mem_product, Nat.mem_divisors]
            exact ⟨⟨Nat.gcd_dvd_right c a, ha0⟩, ⟨Nat.gcd_dvd_right c b, hb0⟩⟩
          · exact (gcd_mul_eq_of_coprime hcop_ab (hd1 ▸ hcd))
        · intro p hp
          simp only [Finset.mem_product, Nat.mem_divisors] at hp
          have hcop_p : Nat.Coprime p.1 p.2 :=
            hcop_ab.coprime_dvd_left hp.1.1 |>.coprime_dvd_right hp.2.1
          have hdiv_eq : d / (p.1 * p.2) = (a / p.1) * (b / p.2) := by
            have hpos : 0 < p.1 * p.2 :=
              Nat.mul_pos (Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero ha0))
                (Nat.pos_of_dvd_of_pos hp.2.1 (Nat.pos_of_ne_zero hb0))
            have hmul : p.1 * p.2 * ((a / p.1) * (b / p.2)) = d := by
              calc
                p.1 * p.2 * ((a / p.1) * (b / p.2))
                    = (p.1 * (a / p.1)) * (p.2 * (b / p.2)) := by ring
                _ = a * b := by rw [Nat.mul_div_cancel' hp.1.1, Nat.mul_div_cancel' hp.2.1]
                _ = d := hd1.symm
            rw [← hmul, Nat.mul_div_cancel_left _ hpos]
          have hgcd_m : Nat.gcd ((a / p.1) * (b / p.2)) m = a / p.1 := by
            have h1 : a / p.1 ∣ m := (Nat.div_dvd_of_dvd hp.1.1).trans (Nat.gcd_dvd_right d m)
            have h2 : Nat.Coprime (b / p.2) m :=
              hcop.symm.coprime_dvd_left ((Nat.div_dvd_of_dvd hp.2.1).trans (Nat.gcd_dvd_right d n))
            rw [h2.gcd_mul_right_cancel (a / p.1), Nat.gcd_eq_left h1]
          have hgcd_n : Nat.gcd ((a / p.1) * (b / p.2)) n = b / p.2 := by
            have h1 : b / p.2 ∣ n := (Nat.div_dvd_of_dvd hp.2.1).trans (Nat.gcd_dvd_right d n)
            have h2 : Nat.Coprime (a / p.1) n :=
              hcop.coprime_dvd_left ((Nat.div_dvd_of_dvd hp.1.1).trans (Nat.gcd_dvd_right d m))
            rw [mul_comm, h2.gcd_mul_right_cancel (b / p.2), Nat.gcd_eq_left h1]
          rw [hdiv_eq, hf.mul _ _ hcop_p]
          dsimp only [g]
          rw [hgcd_m, hgcd_n]
          ring
      rw [hfactor, dirichletConv_dirichletInv_right hf.one a,
          dirichletConv_dirichletInv_right hf.one b, hd1]
      exact (isMult_dirichletOne.mul a b hcop_ab).symm
    have huniq := dirichletInv_unique_on_divisors hf.one
      (Nat.mul_pos (Nat.pos_of_ne_zero hm0) (Nat.pos_of_ne_zero hn0)) hg_conv (m * n) dvd_rfl
    have hgm : Nat.gcd (m * n) m = m := Nat.gcd_eq_right (dvd_mul_right m n)
    have hgn : Nat.gcd (m * n) n = n := Nat.gcd_eq_right (dvd_mul_left n m)
    dsimp only [g] at huniq
    rw [hgm, hgn] at huniq
    exact huniq.symm

/-! ## 2. Euler-tail absolute convergence and strict positivity -/

/-- A positive integer `n` is `P`-smooth (for a finite set `P` of primes) if `1 ≤ n` and every
prime factor of `n` belongs to `P`. -/
def IsSmooth (P : Finset ℕ) (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ∈ P

lemma isSmooth_empty_iff (n : ℕ) : IsSmooth ∅ n ↔ n = 1 := by
  constructor
  · rintro ⟨hn1, h⟩
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    exact absurd (h q hq hqd) (Finset.notMem_empty q)
  · rintro rfl
    refine ⟨le_rfl, fun q hq hqd => absurd hqd hq.not_dvd_one⟩

lemma isMult_eq_prod_primeFactors {g : ℕ → ℝ} (hg : IsMult g) {n : ℕ} (hn : 1 ≤ n) :
    g n = ∏ q ∈ n.primeFactors, g (q ^ (n.factorization q)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp [hg.one]
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hn1
    set e := n.factorization q
    have he_pos : 0 < e := hq.factorization_pos_of_dvd (by omega) hqd
    have hqe_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
    set m := n / q ^ e
    have hmul : q ^ e * m = n := Nat.mul_div_cancel' hqe_dvd
    have hcop : Nat.Coprime (q ^ e) m := by
      refine Nat.Coprime.pow_left e ?_
      rw [hq.coprime_iff_not_dvd]
      intro hqm
      have hqe1 : q ^ (e + 1) ∣ n := by
        rw [pow_succ, ← hmul]
        exact mul_dvd_mul_left (q ^ e) hqm
      have hle := (hq.pow_dvd_iff_le_factorization (by omega)).mp hqe1
      omega
    have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hqe_dvd) (pow_pos hq.pos e)
    have hm_lt : m < n := by
      have hgt1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt he_pos.ne'
      calc m = 1 * m := (one_mul m).symm
        _ < q ^ e * m := Nat.mul_lt_mul_of_pos_right hgt1 hm_pos
        _ = n := hmul
    have hq_not_m : q ∉ m.primeFactors := by
      intro h
      have hqd' := Nat.dvd_of_mem_primeFactors h
      have hcop1 := Nat.Coprime.coprime_dvd_left (dvd_pow_self q he_pos.ne') hcop
      exact hq.not_dvd_one (hcop1.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqd')
    have hpf : n.primeFactors = insert q m.primeFactors := by
      rw [← hmul, Nat.primeFactors_mul (pow_ne_zero e hq.ne_zero) (by omega),
          Nat.primeFactors_pow q he_pos.ne', hq.primeFactors, Finset.singleton_union]
    rw [← hmul, hg.mul _ _ hcop, ih m hm_lt hm_pos, hmul, hpf, Finset.prod_insert hq_not_m]
    congr 1
    refine Finset.prod_congr rfl fun r hr => ?_
    have hr_ne : r ≠ q := fun h => hq_not_m (h ▸ hr)
    have hfac : n.factorization r = m.factorization r := by
      rw [← hmul, Nat.factorization_mul (pow_ne_zero e hq.ne_zero) (by omega),
          Finsupp.add_apply, hq.factorization_pow, Finsupp.single_eq_of_ne hr_ne, zero_add]
    rw [hfac]

/-- **Euler-tail absolute convergence:**
If `g` is multiplicative, vanishes at primes outside a finite set `S_bad`, has summable
`∑' e, |g (q^e)| / q^e` at every prime `q`, and satisfies `∑' e, |g (q^(e+2))| / q^(e+2) ≤ C / q^2`
for all primes `q ∉ S_bad`, then `Summable (fun n => |g n| / n)`. -/
theorem summable_abs_div_of_isMult_euler {g : ℕ → ℝ} (hg : IsMult g)
    (S_bad : Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hprime0 : ∀ q : ℕ, q.Prime → q ∉ S_bad → g q = 0)
    (hlocal : ∀ q : ℕ, q.Prime → Summable (fun e : ℕ => |g (q ^ e)| / (q : ℝ) ^ e))
    (htail : ∀ q : ℕ, q.Prime → q ∉ S_bad →
      (∑' e : ℕ, |g (q ^ (e + 2))| / (q : ℝ) ^ (e + 2)) ≤ C / (q : ℝ) ^ 2) :
    Summable (fun n : ℕ => |g n| / (n : ℝ)) := by
  let Eabs : ℕ → ℝ := fun q => ∑' e : ℕ, |g (q ^ e)| / (q : ℝ) ^ e
  have hEabs_ge1 : ∀ q : ℕ, q.Prime → 1 ≤ Eabs q := by
    intro q hq
    have h0 : |g (q ^ 0)| / (q : ℝ) ^ 0 ≤ Eabs q :=
      (hlocal q hq).le_tsum 0 fun e _ => div_nonneg (abs_nonneg _) (by positivity)
    simpa [hg.one] using h0
  have hEabs_good : ∀ q : ℕ, q.Prime → q ∉ S_bad → Eabs q ≤ Real.exp (C / (q : ℝ) ^ 2) := by
    intro q hq hqbad
    have hsplit1 := (hlocal q hq).tsum_eq_zero_add
    have hloc1 : Summable (fun e : ℕ => |g (q ^ (e + 1))| / (q : ℝ) ^ (e + 1)) :=
      (summable_nat_add_iff 1).mpr (hlocal q hq)
    have hsplit2 := hloc1.tsum_eq_zero_add
    have hEq : Eabs q = 1 + ∑' e : ℕ, |g (q ^ (e + 2))| / (q : ℝ) ^ (e + 2) := by
      dsimp only [Eabs]
      rw [hsplit1, hsplit2]
      simp [hg.one, hprime0 q hq hqbad]
    rw [hEq]
    have h1 : 1 + ∑' e : ℕ, |g (q ^ (e + 2))| / (q : ℝ) ^ (e + 2) ≤ 1 + C / (q : ℝ) ^ 2 := by
      linarith [htail q hq hqbad]
    exact h1.trans (by linarith [Real.add_one_le_exp (C / (q : ℝ) ^ 2)])
  have hinv2_sum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    simp [Real.summable_nat_pow_inv]
  let B_bad : ℝ := ∏ q ∈ S_bad.filter Nat.Prime, Eabs q
  have hB_bad_pos : 0 ≤ B_bad :=
    Finset.prod_nonneg fun q hq => by linarith [hEabs_ge1 q (Finset.mem_filter.mp hq).2]
  let Bound : ℝ := B_bad * Real.exp (C * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2)
  refine summable_of_sum_range_le (c := Bound)
    (fun n => div_nonneg (abs_nonneg _) (Nat.cast_nonneg n)) fun N => ?_
  -- Bound `∑_{n < N} |g n| / n` by `∏_{q ≤ N, prime} Eabs q`.
  let PN : Finset ℕ := (Finset.range N).filter Nat.Prime
  have hsum_le_prod :
      (∑ n ∈ Finset.range N, |g n| / (n : ℝ)) ≤ ∏ q ∈ PN, Eabs q := by
    have hdrop0 :
        (∑ n ∈ Finset.range N, |g n| / (n : ℝ)) =
          ∑ n ∈ (Finset.range N).filter (fun n => 1 ≤ n), |g n| / (n : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
      have hn0 : n = 0 := by
        simp only [Finset.mem_filter] at hnot
        have : ¬ 1 ≤ n := fun h => hnot ⟨hn, h⟩
        omega
      simp [hn0]
    rw [hdrop0]
    -- Inject `{n < N | 1 ≤ n}` into `PN → Fin (N + 1)` via `n ↦ (q ↦ n.factorization q)`.
    let φ : ℕ → (PN → Fin (N + 1)) := fun n q =>
      ⟨min (n.factorization q.1) N, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hfac_le : ∀ n ∈ (Finset.range N).filter (fun n => 1 ≤ n), ∀ q : PN,
        n.factorization q.1 ≤ N := by
      intro n hn q
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      have hq : q.1.Prime := (Finset.mem_filter.mp q.2).2
      have hpow : q.1 ^ (n.factorization q.1) ≤ n :=
        Nat.le_of_dvd hn.2 (Nat.ordProj_dvd n q.1)
      have h2 : n.factorization q.1 < q.1 ^ (n.factorization q.1) :=
        Nat.lt_pow_self hq.one_lt
      omega
    have hterm : ∀ n ∈ (Finset.range N).filter (fun n => 1 ≤ n),
        |g n| / (n : ℝ) =
          ∏ q : PN, |g (q.1 ^ (φ n q).1)| / (q.1 : ℝ) ^ (φ n q).1 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_filter.mp hn).2
      have hnN : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      have hpf_sub : n.primeFactors ⊆ PN := by
        intro q hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.prime_of_mem_primeFactors hq⟩
        exact lt_of_le_of_lt (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hq)) hnN
      have hgn : g n = ∏ q ∈ PN, g (q ^ (n.factorization q)) := by
        rw [isMult_eq_prod_primeFactors hg hn1]
        refine Finset.prod_subset hpf_sub fun q _ hnot => ?_
        have h0 : n.factorization q = 0 :=
          Nat.factorization_eq_zero_of_not_dvd fun hd =>
            hnot (Nat.mem_primeFactors.mpr ⟨(Finset.mem_filter.mp ‹q ∈ PN›).2, hd, by omega⟩)
        simp [h0, hg.one]
      have hn_prod : (n : ℝ) = ∏ q ∈ PN, (q : ℝ) ^ (n.factorization q) := by
        have hnat : n = ∏ q ∈ PN, q ^ (n.factorization q) := by
          conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)]
          rw [Finsupp.prod]
          refine Finset.prod_subset ?_ fun q _ hnot => ?_
          · intro q hq
            exact hpf_sub (Nat.support_factorization n ▸ hq)
          · have h0 : n.factorization q = 0 := Finsupp.notMem_support_iff.mp hnot
            simp [h0]
        conv_lhs => rw [hnat]
        push_cast
        rfl
      rw [hgn, hn_prod, Finset.abs_prod, ← Finset.prod_div_distrib, ← Finset.prod_attach]
      refine Finset.prod_congr rfl fun q _ => ?_
      have hmin : (φ n q).1 = n.factorization q.1 := min_eq_left (hfac_le n hn q)
      rw [hmin]
    have hφ_inj : Set.InjOn φ ((Finset.range N).filter (fun n => 1 ≤ n) : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 : 1 ≤ n₁ := (Finset.mem_filter.mp hn₁).2
      have h2 : 1 ≤ n₂ := (Finset.mem_filter.mp hn₂).2
      have h1N : n₁ < N := Finset.mem_range.mp (Finset.mem_filter.mp hn₁).1
      have h2N : n₂ < N := Finset.mem_range.mp (Finset.mem_filter.mp hn₂).1
      apply Nat.eq_of_factorization_eq (by omega) (by omega)
      intro q
      by_cases hq : q ∈ PN
      · have hqeq := congrArg Fin.val (congrFun heq ⟨q, hq⟩)
        dsimp only [φ] at hqeq
        rwa [min_eq_left (hfac_le n₁ hn₁ ⟨q, hq⟩), min_eq_left (hfac_le n₂ hn₂ ⟨q, hq⟩)] at hqeq
      · have hzero : ∀ m : ℕ, 1 ≤ m → m < N → m.factorization q = 0 := by
          intro m hm1 hmN
          by_contra hne
          have hqp : q.Prime := Nat.prime_of_mem_primeFactors
            (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne)
          have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors
            (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne)
          exact hq (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (lt_of_le_of_lt (Nat.le_of_dvd hm1 hqd) hmN), hqp⟩)
        rw [hzero n₁ h1 h1N, hzero n₂ h2 h2N]
    calc
      (∑ n ∈ (Finset.range N).filter (fun n => 1 ≤ n), |g n| / (n : ℝ))
          = ∑ n ∈ (Finset.range N).filter (fun n => 1 ≤ n),
              ∏ q : PN, |g (q.1 ^ (φ n q).1)| / (q.1 : ℝ) ^ (φ n q).1 :=
            Finset.sum_congr rfl hterm
      _ = ∑ e ∈ ((Finset.range N).filter (fun n => 1 ≤ n)).image φ,
              ∏ q : PN, |g (q.1 ^ (e q).1)| / (q.1 : ℝ) ^ (e q).1 :=
            (Finset.sum_image (f := fun e : PN → Fin (N + 1) =>
              ∏ q : PN, |g (q.1 ^ (e q).1)| / (q.1 : ℝ) ^ (e q).1) hφ_inj).symm
      _ ≤ ∑ e : PN → Fin (N + 1),
              ∏ q : PN, |g (q.1 ^ (e q).1)| / (q.1 : ℝ) ^ (e q).1 :=
            Finset.sum_le_univ_sum_of_nonneg fun e =>
              Finset.prod_nonneg fun q _ => div_nonneg (abs_nonneg _) (by positivity)
      _ = ∏ q : PN, ∑ j : Fin (N + 1), |g (q.1 ^ j.1)| / (q.1 : ℝ) ^ j.1 :=
            (Fintype.prod_sum (fun (q : PN) (j : Fin (N + 1)) =>
              |g (q.1 ^ j.1)| / (q.1 : ℝ) ^ j.1)).symm
      _ ≤ ∏ q : PN, Eabs q.1 := by
            refine prod_le_prod_real Finset.univ
              (fun q _ => Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (by positivity))
              fun q _ => ?_
            rw [Fin.sum_univ_eq_sum_range (fun j => |g (q.1 ^ j)| / (q.1 : ℝ) ^ j)]
            exact (hlocal q.1 (Finset.mem_filter.mp q.2).2).sum_le_tsum _
              (fun e _ => div_nonneg (abs_nonneg _) (by positivity))
      _ = ∏ q ∈ PN, Eabs q := Finset.prod_attach PN Eabs
  -- Split `∏_{q ∈ PN} Eabs q` into `q ∈ S_bad` and `q ∉ S_bad`.
  have hprod_split :
      (∏ q ∈ PN, Eabs q) =
        (∏ q ∈ PN.filter (· ∈ S_bad), Eabs q) * (∏ q ∈ PN.filter (· ∉ S_bad), Eabs q) :=
    (Finset.prod_filter_mul_prod_filter_not PN (· ∈ S_bad) Eabs).symm
  have hbad_le : (∏ q ∈ PN.filter (· ∈ S_bad), Eabs q) ≤ B_bad := by
    refine prod_le_prod_of_subset_one_le_real ?_ fun q hq =>
      hEabs_ge1 q (Finset.mem_filter.mp hq).2
    intro q hq
    simp only [PN, Finset.mem_filter] at hq ⊢
    exact ⟨hq.2, hq.1.2⟩
  have hgood_le :
      (∏ q ∈ PN.filter (· ∉ S_bad), Eabs q) ≤
        Real.exp (C * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) := by
    have h1 :
        (∏ q ∈ PN.filter (· ∉ S_bad), Eabs q) ≤
          ∏ q ∈ PN.filter (· ∉ S_bad), Real.exp (C / (q : ℝ) ^ 2) := by
      refine prod_le_prod_real (PN.filter (· ∉ S_bad))
        (fun q hq => by linarith [hEabs_ge1 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2])
        fun q hq =>
          hEabs_good q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
            (Finset.mem_filter.mp hq).2
    rw [← Real.exp_sum] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have h2 :
        (∑ q ∈ PN.filter (· ∉ S_bad), C / (q : ℝ) ^ 2) =
          C * ∑ q ∈ PN.filter (· ∉ S_bad), (1 : ℝ) / (q : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left
      (hinv2_sum.sum_le_tsum _ fun n _ => by positivity) hC
  calc
    (∑ n ∈ Finset.range N, |g n| / (n : ℝ)) ≤ ∏ q ∈ PN, Eabs q := hsum_le_prod
    _ = (∏ q ∈ PN.filter (· ∈ S_bad), Eabs q) * (∏ q ∈ PN.filter (· ∉ S_bad), Eabs q) := hprod_split
    _ ≤ B_bad * Real.exp (C * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) :=
      mul_le_mul hbad_le hgood_le
        (Finset.prod_nonneg fun q hq => by
          linarith [hEabs_ge1 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2])
        hB_bad_pos

/-- Finite Euler product identity on `P`-smooth integers: for any finite set `P` of primes
and multiplicative `g` with `Summable (fun n => |g n| / n)`,
`∑' n, (if IsSmooth P n then g n / n else 0) = ∏ q ∈ P, ∑' e, g (q ^ e) / q ^ e`. -/
theorem tsum_smooth_eq_euler_prod {g : ℕ → ℝ} (hg : IsMult g)
    (hg_abs : Summable (fun n : ℕ => |g n| / (n : ℝ))) :
    ∀ P : Finset ℕ, (∀ q ∈ P, q.Prime) →
      (∑' n : ℕ, if IsSmooth P n then g n / (n : ℝ) else 0) =
        ∏ q ∈ P, ∑' e : ℕ, g (q ^ e) / (q : ℝ) ^ e := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.prod_empty]
    rw [tsum_eq_single 1]
    · simp [isSmooth_empty_iff, hg.one]
    · intro n hn
      simp [isSmooth_empty_iff, hn]
  | @insert q P hqP ih =>
    intro hprime
    have hq : q.Prime := hprime q (Finset.mem_insert_self q P)
    have hP : ∀ r ∈ P, r.Prime := fun r hr => hprime r (Finset.mem_insert_of_mem hr)
    rw [Finset.prod_insert hqP, ← ih hP]
    -- Local summability of `|g (q^e)| / q^e` and `|g m| / m` on `P`-smooth `m`.
    have hloc_abs : Summable (fun e : ℕ => ‖g (q ^ e) / (q : ℝ) ^ e‖) := by
      have hinj : Function.Injective (fun e : ℕ => q ^ e) := Nat.pow_right_injective hq.two_le
      have hcomp := hg_abs.comp_injective hinj
      refine hcomp.congr fun e => ?_
      simp [Real.norm_eq_abs]
    have hP_abs : Summable (fun m : ℕ => ‖if IsSmooth P m then g m / (m : ℝ) else 0‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hg_abs
      split_ifs
      · simp [Real.norm_eq_abs]
      · rw [norm_zero]
        exact div_nonneg (abs_nonneg (g m)) (Nat.cast_nonneg m)
    -- Multiply the two absolutely convergent series via `tsum_mul_tsum_of_summable_norm`.
    rw [tsum_mul_tsum_of_summable_norm hloc_abs hP_abs]
    -- Reindex `(e, m) ↦ q^e * m` between `{e, m | IsSmooth P m}` and `{n | IsSmooth (insert q P) n}`.
    let f2 : ℕ × ℕ → ℝ := fun em =>
      (g (q ^ em.1) / (q : ℝ) ^ em.1) * (if IsSmooth P em.2 then g em.2 / (em.2 : ℝ) else 0)
    let f1 : ℕ → ℝ := fun n => if IsSmooth (insert q P) n then g n / (n : ℝ) else 0
    -- Every nonzero term of `f1` matches a unique `(e, m)` with `IsSmooth P m` and `q^e * m = n`.
    change ∑' n : ℕ, f1 n = ∑' z : ℕ × ℕ, f2 z
    refine tsum_eq_tsum_of_ne_zero_bij (fun (p : Function.support f2) => q ^ p.1.1 * p.1.2)
      ?_ ?_ ?_
    · -- Injectivity on `support f2`.
      intro p₁ p₂ heq
      dsimp only at heq
      have hp1 : IsSmooth P p₁.1.2 := by
        by_contra h; exact p₁.2 (by simp [f2, h])
      have hp2 : IsSmooth P p₂.1.2 := by
        by_contra h; exact p₂.2 (by simp [f2, h])
      have hq_not1 : ¬ q ∣ p₁.1.2 := fun hd => hqP (hp1.2 q hq hd)
      have hq_not2 : ¬ q ∣ p₂.1.2 := fun hd => hqP (hp2.2 q hq hd)
      have he1 : (q ^ p₁.1.1 * p₁.1.2).factorization q = p₁.1.1 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (Nat.pos_iff_ne_zero.mp hp1.1),
            Finsupp.add_apply, hq.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hq_not1, add_zero]
      have he2 : (q ^ p₂.1.1 * p₂.1.2).factorization q = p₂.1.1 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (Nat.pos_iff_ne_zero.mp hp2.1),
            Finsupp.add_apply, hq.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hq_not2, add_zero]
      have hfst : p₁.1.1 = p₂.1.1 := by rw [← he1, heq, he2]
      have hsnd : p₁.1.2 = p₂.1.2 :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _) (hfst ▸ heq)
      exact Subtype.ext (Prod.ext hfst hsnd)
    · -- Surjectivity onto `support f1`.
      intro n hn
      have hnsm : IsSmooth (insert q P) n := by
        by_contra h; exact hn (by simp [f1, h])
      set e := n.factorization q
      set m := n / q ^ e
      have hqe_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
      have hmul : q ^ e * m = n := Nat.mul_div_cancel' hqe_dvd
      have hm_sm : IsSmooth P m := by
        refine ⟨Nat.div_pos (Nat.le_of_dvd hnsm.1 hqe_dvd) (pow_pos hq.pos e), fun r hr hrd => ?_⟩
        have hr_in := hnsm.2 r hr (hrd.trans (Nat.div_dvd_of_dvd hqe_dvd))
        rcases Finset.mem_insert.mp hr_in with hrq | hrP
        · exfalso
          rw [hrq] at hrd
          have hqe1 : q ^ (e + 1) ∣ n := by
            rw [pow_succ, ← hmul]; exact mul_dvd_mul_left (q ^ e) hrd
          have hle := (hq.pow_dvd_iff_le_factorization (Nat.pos_iff_ne_zero.mp hnsm.1)).mp hqe1
          omega
        · exact hrP
      have hcop : Nat.Coprime (q ^ e) m :=
        Nat.Coprime.pow_left e (hq.coprime_iff_not_dvd.mpr fun hd => hqP (hm_sm.2 q hq hd))
      have hval : f2 (e, m) = f1 n := by
        simp only [f2, f1, hm_sm, hnsm, ↓reduceIte]
        rw [← hmul, hg.mul _ _ hcop, Nat.cast_mul, Nat.cast_pow]
        ring
      have hsupp : (e, m) ∈ Function.support f2 := by
        rw [Function.mem_support, hval]
        exact hn
      exact ⟨⟨(e, m), hsupp⟩, hmul⟩
    · -- Value equality on `support f2`.
      intro p
      have hp : IsSmooth P p.1.2 := by
        by_contra h; exact p.2 (by simp [f2, h])
      have hcop : Nat.Coprime (q ^ p.1.1) p.1.2 :=
        Nat.Coprime.pow_left p.1.1 (hq.coprime_iff_not_dvd.mpr fun hd => hqP (hp.2 q hq hd))
      have hsm_prod : IsSmooth (insert q P) (q ^ p.1.1 * p.1.2) := by
        refine ⟨Nat.mul_pos (pow_pos hq.pos _) hp.1, fun r hr hrd => ?_⟩
        rcases hr.dvd_mul.mp hrd with hrq | hrm
        · have hrq' := hr.dvd_of_dvd_pow hrq
          rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp hrq']
          exact Finset.mem_insert_self q P
        · exact Finset.mem_insert_of_mem (hp.2 r hr hrm)
      simp only [f2, f1, hp, hsm_prod, ↓reduceIte]
      rw [hg.mul _ _ hcop, Nat.cast_mul, Nat.cast_pow]
      ring

/-- Elementary inequality: `Real.exp (-2 * x) ≤ 1 - x` for `0 ≤ x ≤ 1 / 2`. -/
lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
  have hpos : 0 < Real.exp (2 * x) := Real.exp_pos _
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_le_comm₀ hpos (by linarith)]
  have h2 : (1 - x) * (1 + 2 * x) = 1 + x * (1 - 2 * x) := by ring
  have h3 : 1 ≤ (1 - x) * (1 + 2 * x) := by
    rw [h2]; nlinarith
  have h4 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_comm₀ (by linarith) (by linarith)]
    exact inv_le_of_inv_le₀ (by linarith) (by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith)
  exact h4.trans h1

/-- **Strict positivity of the Euler tail `G(1) > 0`:**
Under the convergence hypotheses of `summable_abs_div_of_isMult_euler` plus positivity of
every local Euler factor `0 < ∑' e, g (q ^ e) / q ^ e`, we have
`0 < ∑' n : ℕ, if 1 ≤ n then g n / n else 0`. -/
theorem tsum_div_pos_of_isMult_euler_pos {g : ℕ → ℝ} (hg : IsMult g)
    (S_bad : Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hprime0 : ∀ q : ℕ, q.Prime → q ∉ S_bad → g q = 0)
    (hlocal : ∀ q : ℕ, q.Prime → Summable (fun e : ℕ => |g (q ^ e)| / (q : ℝ) ^ e))
    (htail : ∀ q : ℕ, q.Prime → q ∉ S_bad →
      (∑' e : ℕ, |g (q ^ (e + 2))| / (q : ℝ) ^ (e + 2)) ≤ C / (q : ℝ) ^ 2)
    (hEulerPos : ∀ q : ℕ, q.Prime → 0 < ∑' e : ℕ, g (q ^ e) / (q : ℝ) ^ e) :
    0 < ∑' n : ℕ, if 1 ≤ n then g n / (n : ℝ) else 0 := by
  have hg_abs : Summable (fun n : ℕ => |g n| / (n : ℝ)) :=
    summable_abs_div_of_isMult_euler hg S_bad C hC hprime0 hlocal htail
  let E : ℕ → ℝ := fun q => ∑' e : ℕ, g (q ^ e) / (q : ℝ) ^ e
  let PM : ℕ → Finset ℕ := fun M => (Finset.range (M + 1)).filter Nat.Prime
  -- Smooth sums converge to `∑' n, if 1 ≤ n then g n / n else 0` by dominated convergence.
  have htend :
      Tendsto (fun M : ℕ => ∏ q ∈ PM M, E q) atTop
        (𝓝 (∑' n : ℕ, if 1 ≤ n then g n / (n : ℝ) else 0)) := by
    have hEq : ∀ M : ℕ,
        (∏ q ∈ PM M, E q) = ∑' n : ℕ, if IsSmooth (PM M) n then g n / (n : ℝ) else 0 :=
      fun M => (tsum_smooth_eq_euler_prod hg hg_abs (PM M)
        fun q hq => (Finset.mem_filter.mp hq).2).symm
    simp_rw [hEq]
    refine tendsto_tsum_of_dominated_convergence hg_abs (fun n => ?_) ?_
    · by_cases hn : 1 ≤ n
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n] with M hM
        have hsm : IsSmooth (PM M) n := by
          refine ⟨hn, fun q hq hqd => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hq⟩⟩
          exact Nat.lt_succ_of_le ((Nat.le_of_dvd hn hqd).trans hM)
        simp [hn, hsm]
      · simp [IsSmooth, hn]
    · refine Eventually.of_forall fun M n => ?_
      rw [Real.norm_eq_abs]
      split_ifs
      · simp [abs_div]
      · rw [abs_zero]
        exact div_nonneg (abs_nonneg (g n)) (Nat.cast_nonneg n)
  -- Pick `M₀` above `S_bad` and `√(2 * C)` so every prime `q > M₀` has `C / q^2 ≤ 1 / 2`.
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C)
  let M₀ : ℕ := max (S_bad.sup id) (max K 1)
  have hbase_pos : 0 < ∏ q ∈ PM M₀, E q :=
    Finset.prod_pos fun q hq => hEulerPos q (Finset.mem_filter.mp hq).2
  have hinv2_sum : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
    simp [Real.summable_nat_pow_inv]
  let L : ℝ := (∏ q ∈ PM M₀, E q) * Real.exp (-2 * C * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2)
  have hL_pos : 0 < L := mul_pos hbase_pos (Real.exp_pos _)
  have hge : ∀ᶠ M : ℕ in atTop, L ≤ ∏ q ∈ PM M, E q := by
    filter_upwards [eventually_ge_atTop M₀] with M hM
    have hsub : PM M₀ ⊆ PM M := fun q hq => by
      simp only [PM, Finset.mem_filter, Finset.mem_range] at hq ⊢
      exact ⟨by omega, hq.2⟩
    have hsplit : (∏ q ∈ PM M, E q) = (∏ q ∈ PM M₀, E q) * (∏ q ∈ PM M \ PM M₀, E q) :=
      (Finset.prod_sdiff hsub).symm.trans (mul_comm _ _)
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ hbase_pos.le
    have htail_lb : ∀ q ∈ PM M \ PM M₀, Real.exp (-2 * (C / (q : ℝ) ^ 2)) ≤ E q := by
      intro q hq
      have hqM := (Finset.mem_sdiff.mp hq).1
      have hqM0 := (Finset.mem_sdiff.mp hq).2
      have hqp : q.Prime := (Finset.mem_filter.mp hqM).2
      have hq_gt : M₀ < q := by
        by_contra hle
        push Not at hle
        exact hqM0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hqp⟩)
      have hq_not_bad : q ∉ S_bad := by
        intro hbad
        have hle : q ≤ S_bad.sup id := Finset.le_sup (f := id) hbad
        have : q ≤ M₀ := hle.trans (le_max_left _ _)
        omega
      have hCq_le : C / (q : ℝ) ^ 2 ≤ 1 / 2 := by
        have hqK : K < q := lt_of_le_of_lt ((le_max_left K 1).trans (le_max_right _ _)) hq_gt
        have hq1 : 1 ≤ q := by omega
        have hq_sq : (q : ℝ) ≤ (q : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
          nlinarith
        have h2C_le : 2 * C ≤ (q : ℝ) ^ 2 := by
          have hKr : 2 * C < (K : ℝ) := hK
          have hKq : (K : ℝ) < (q : ℝ) := by exact_mod_cast hqK
          linarith
        have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
        rw [div_le_iff₀ hq2pos]
        linarith
      have hE_ge : 1 - C / (q : ℝ) ^ 2 ≤ E q := by
        have hloc_g : Summable (fun e : ℕ => g (q ^ e) / (q : ℝ) ^ e) :=
          Summable.of_norm ((hlocal q hqp).congr fun e => by simp [Real.norm_eq_abs])
        have hsplit1 := hloc_g.tsum_eq_zero_add
        have hloc_g1 : Summable (fun e : ℕ => g (q ^ (e + 1)) / (q : ℝ) ^ (e + 1)) :=
          (summable_nat_add_iff 1).mpr hloc_g
        have hsplit2 := hloc_g1.tsum_eq_zero_add
        have hEq : E q = 1 + ∑' e : ℕ, g (q ^ (e + 2)) / (q : ℝ) ^ (e + 2) := by
          dsimp only [E]
          rw [hsplit1, hsplit2]
          simp [hg.one, hprime0 q hqp hq_not_bad]
        have habs_le :
            |∑' e : ℕ, g (q ^ (e + 2)) / (q : ℝ) ^ (e + 2)| ≤ C / (q : ℝ) ^ 2 := by
          have hloc2 : Summable (fun e : ℕ => |g (q ^ (e + 2))| / (q : ℝ) ^ (e + 2)) :=
            (summable_nat_add_iff 2).mpr (hlocal q hqp)
          have hnorm := norm_tsum_le_tsum_norm (f := fun e : ℕ => g (q ^ (e + 2)) / (q : ℝ) ^ (e + 2))
            (hloc2.congr fun e => by simp [Real.norm_eq_abs])
          have hnorm' :
              |∑' e : ℕ, g (q ^ (e + 2)) / (q : ℝ) ^ (e + 2)| ≤
                ∑' e : ℕ, |g (q ^ (e + 2))| / (q : ℝ) ^ (e + 2) := by
            simpa [Real.norm_eq_abs, abs_div] using hnorm
          exact hnorm'.trans (htail q hqp hq_not_bad)
        rw [hEq]
        linarith [(abs_le.mp habs_le).1]
      exact (exp_neg_two_mul_le_one_sub (by positivity) hCq_le).trans hE_ge
    calc
      Real.exp (-2 * C * ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2)
          ≤ Real.exp (∑ q ∈ PM M \ PM M₀, -2 * (C / (q : ℝ) ^ 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hsum_eq :
                (∑ q ∈ PM M \ PM M₀, -2 * (C / (q : ℝ) ^ 2)) =
                  (-2 * C) * ∑ q ∈ PM M \ PM M₀, (1 : ℝ) / (q : ℝ) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ => by ring
            rw [hsum_eq]
            have hle := hinv2_sum.sum_le_tsum (PM M \ PM M₀) fun n _ => by positivity
            nlinarith
      _ = ∏ q ∈ PM M \ PM M₀, Real.exp (-2 * (C / (q : ℝ) ^ 2)) := Real.exp_sum _ _
      _ ≤ ∏ q ∈ PM M \ PM M₀, E q :=
            prod_le_prod_real (PM M \ PM M₀) (fun q _ => (Real.exp_pos _).le) htail_lb
  exact lt_of_lt_of_le hL_pos (ge_of_tendsto htend hge)

/-! ## 3. Plug-in to `D_sum G S` via `ConductorConvolution` -/

/-- Main-term Dirichlet convolution `F = ∏*_{H ∈ cyclicSubgroups G} a H`. -/
abbrev conductorMainConv {G : Type*} [Group G] [Fintype G] (a : Subgroup G → ℕ → ℝ) : ℕ → ℝ :=
  listDirichletConv ((cyclicSubgroups G).toList.map a)

/-- Exact Euler-tail correction `g = w_G * F⁻¹`. -/
abbrev conductorEulerTail {G : Type*} [Group G] [Fintype G] (S : PrimeSet)
    (a : Subgroup G → ℕ → ℝ) : ℕ → ℝ :=
  dirichletConv (sqfreeMult (fun q => (localWeight G S q : ℝ))) (dirichletInv (conductorMainConv a))

/-- **Conductor Euler-Factor Reduction:**
Given multiplicative nonnegative ideal-counting functions `a C` (`C ∈ cyclicSubgroups G`)
with linear asymptotics `partialSum (a C) x ~ κ C * x` and matching prime values
`a C q = if |C| ∣ q - 1 then φ(|C|) else 0` outside `S`, together with `O(q⁻²)` prime-power
tail control and local Euler-factor positivity for `g := conductorEulerTail S a`,
concludes `HasLogPowerAsymptotic (D_sum G S) (tau G - 1) c`! -/
theorem hasLogPowerAsymptotic_D_sum_of_local_euler
    {G : Type*} [Group G] [Fintype G] [Nontrivial G]
    (S : PrimeSet) (S_bad : Finset ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hS_sub : ∀ q : Nat.Primes, q ∈ S → q.val ∈ S_bad)
    (a : Subgroup G → ℕ → ℝ) (κ : Subgroup G → ℝ)
    (ha_mult : ∀ H ∈ cyclicSubgroups G, IsMult (a H))
    (ha_nonneg : ∀ H ∈ cyclicSubgroups G, ∀ n, 0 ≤ a H n)
    (ha_asymp : ∀ H ∈ cyclicSubgroups G, HasLogPowerAsymptotic (partialSum (a H)) 0 (κ H))
    (ha_prime : ∀ H ∈ cyclicSubgroups G, ∀ q : Nat.Primes, q ∉ S →
      a H q.val = if Nat.card H ∣ q.val - 1 then (Nat.totient (Nat.card H) : ℝ) else 0)
    (hlocal : ∀ q : ℕ, q.Prime →
      Summable (fun e : ℕ => |conductorEulerTail S a (q ^ e)| / (q : ℝ) ^ e))
    (htail : ∀ q : ℕ, q.Prime → q ∉ S_bad →
      (∑' e : ℕ, |conductorEulerTail S a (q ^ (e + 2))| / (q : ℝ) ^ (e + 2)) ≤ C / (q : ℝ) ^ 2)
    (hEulerPos : ∀ q : ℕ, q.Prime →
      0 < ∑' e : ℕ, conductorEulerTail S a (q ^ e) / (q : ℝ) ^ e) :
    HasLogPowerAsymptotic (D_sum G S) (tau G - 1)
      (((∏ H ∈ cyclicSubgroups G, κ H) / (Nat.factorial (tau G - 1) : ℝ)) *
        ∑' n : ℕ, if 1 ≤ n then conductorEulerTail S a n / (n : ℝ) else 0) := by
  let L := (cyclicSubgroups G).toList
  have hF_mult : IsMult (conductorMainConv a) :=
    isMult_listDirichletConv (L.map a) fun f hf => by
      rcases List.mem_map.mp hf with ⟨H, hH, rfl⟩
      exact ha_mult H (Finset.mem_toList.mp hH)
  have hg_mult : IsMult (conductorEulerTail S a) :=
    isMult_dirichletConv (isMult_sqfreeMult _) (isMult_dirichletInv hF_mult)
  have hg_prime0 : ∀ q : ℕ, q.Prime → q ∉ S_bad → conductorEulerTail S a q = 0 := by
    intro q hqp hqbad
    let qp : Nat.Primes := ⟨q, hqp⟩
    have hqS : qp ∉ S := fun h => hqbad (hS_sub qp h)
    have hF_q : conductorMainConv a q = (localWeight G S qp : ℝ) := by
      have hlist := listDirichletConv_prime (L.map a) (fun f hf => by
        rcases List.mem_map.mp hf with ⟨H, hH, rfl⟩
        exact (ha_mult H (Finset.mem_toList.mp hH)).one) hqp
      change listDirichletConv (L.map a) q = _
      rw [hlist, List.map_map]
      have hsum_eq : (L.map (fun H => a H q)).sum =
          ∑ H ∈ cyclicSubgroups G, a H q := by
        simp [L]
      rw [show List.map ((fun f : ℕ → ℝ => f q) ∘ a) L = L.map (fun H => a H q) from rfl,
          hsum_eq]
      simp only [localWeight, hqS, ↓reduceIte, Nat.cast_sum]
      refine Finset.sum_congr rfl fun H hH => ?_
      rw [ha_prime H hH qp hqS]
      split_ifs <;> simp
    have hwg_q : sqfreeMult (fun r => (localWeight G S r : ℝ)) q = (localWeight G S qp : ℝ) :=
      sqfreeMult_prime _ qp
    change dirichletConv (sqfreeMult (fun r => (localWeight G S r : ℝ)))
      (dirichletInv (conductorMainConv a)) q = 0
    rw [dirichletConv_prime (sqfreeMult_one _) (dirichletInv_one _) hqp,
        dirichletInv_prime hF_mult.one hqp, hwg_q, hF_q, add_neg_cancel]
  have hg_abs : Summable (fun n : ℕ => |conductorEulerTail S a n| / (n : ℝ)) :=
    summable_abs_div_of_isMult_euler hg_mult S_bad C hC hg_prime0 hlocal htail
  have hg_pos : 0 < ∑' n : ℕ, if 1 ≤ n then conductorEulerTail S a n / (n : ℝ) else 0 :=
    tsum_div_pos_of_isMult_euler_pos hg_mult S_bad C hC hg_prime0 hlocal htail hEulerPos
  have hfactor : ∀ n : ℕ, 1 ≤ n →
      sqfreeMult (fun q => (localWeight G S q : ℝ)) n =
        dirichletConv (conductorMainConv a) (conductorEulerTail S a) n := by
    intro n hn
    have hcomm_fn : dirichletConv (sqfreeMult (fun q => (localWeight G S q : ℝ)))
        (conductorMainConv a) =
        dirichletConv (conductorMainConv a) (sqfreeMult (fun q => (localWeight G S q : ℝ))) :=
      funext fun k => dirichletConv_comm _ _ k
    calc
      sqfreeMult (fun q => (localWeight G S q : ℝ)) n
          = dirichletConv (sqfreeMult (fun q => (localWeight G S q : ℝ))) dirichletOne n :=
            (dirichletConv_one_right _ hn).symm
      _ = dirichletConv (sqfreeMult (fun q => (localWeight G S q : ℝ)))
            (dirichletConv (conductorMainConv a) (dirichletInv (conductorMainConv a))) n := by
            change ∑ d ∈ n.divisors, sqfreeMult (fun q => (localWeight G S q : ℝ)) d *
                dirichletOne (n / d) =
              ∑ d ∈ n.divisors, sqfreeMult (fun q => (localWeight G S q : ℝ)) d *
                dirichletConv (conductorMainConv a) (dirichletInv (conductorMainConv a)) (n / d)
            refine Finset.sum_congr rfl fun d _ => by
              rw [dirichletConv_dirichletInv_right hF_mult.one]
      _ = dirichletConv (conductorMainConv a) (conductorEulerTail S a) n := by
            rw [← dirichletConv_assoc, hcomm_fn, dirichletConv_assoc]
  exact hasLogPowerAsymptotic_D_sum_of_factorization S a κ (conductorEulerTail S a)
    ha_nonneg ha_asymp hg_abs hg_pos hfactor

end ECPoints.Conductor

#print axioms ECPoints.Conductor.dirichletConv_assoc
#print axioms ECPoints.Conductor.isMult_sqfreeMult
#print axioms ECPoints.Conductor.isMult_dirichletConv
#print axioms ECPoints.Conductor.isMult_dirichletInv
#print axioms ECPoints.Conductor.summable_abs_div_of_isMult_euler
#print axioms ECPoints.Conductor.tsum_smooth_eq_euler_prod
#print axioms ECPoints.Conductor.tsum_div_pos_of_isMult_euler_pos
#print axioms ECPoints.Conductor.hasLogPowerAsymptotic_D_sum_of_local_euler
