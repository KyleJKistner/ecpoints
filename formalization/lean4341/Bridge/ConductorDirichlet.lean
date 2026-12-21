import Bridge.ConductorDedekind
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Unconditional Conductor Asymptotic via Dirichlet Character Convolutions

Constructs for every `m ≥ 1` the cyclotomic norm-counting function
`cycloNormCount m : ℕ → ℝ` as the Dirichlet convolution of all `φ(m)` complex Dirichlet
characters modulo `m`, and proves unconditionally (zero `sorry`, standard axioms only):

1. **Exact local Euler polynomial (`prod_one_sub_char_X`):** at every prime `q ∤ m` with
   `f = orderOf (ZMod.unitOfCoprime q hcop)`,
   `∏_{χ mod m} (1 - χ(q) X) = (1 - X^f)^{φ(m)/f}` in `ℂ[X]`.
   Hence `cycloNormCount m` is real-valued, nonnegative, multiplicative, has inverse-polynomial
   local Euler factors of degree `≤ φ(m)`, and satisfies
   `cycloNormCount m q = if m ∣ q - 1 then φ(m) else 0` at every prime `q`.
2. **Linear asymptotic (`hasLogPowerAsymptotic_cycloNormCount`):** via elementary Dirichlet
   hyperbola convolution, discrete Abel summation to `L(1, χ)` (using `LFunction_eq_LSeries`
   + `differentiable_LFunction`), and Mathlib's nonvanishing `LFunction_ne_zero_of_one_le_re`,
   `partialSum (cycloNormCount m) x ~ κ_m * x` with `κ_m > 0`.
3. **Unconditional `D_sum G S` asymptotic (`exists_hasLogPowerAsymptotic_D_sum`):**
   for EVERY finite nontrivial group `G` and EVERY finite prime set `S`,
   `∃ c, HasLogPowerAsymptotic (D_sum G S) (tau G - 1) c`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace ECPoints.Conductor

open Filter Topology Polynomial
open scoped Classical BigOperators

/-! ## 1. Complex Dirichlet and Cauchy convolutions -/

/-- Complex Dirichlet convolution on `ℕ → ℂ`. -/
def dirichletConvC (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, f d * g (n / d)

/-- Complex Dirichlet identity (`1` at `1`, `0` elsewhere). -/
def dirichletOneC (n : ℕ) : ℂ :=
  if n = 1 then 1 else 0

/-- Iterated complex Dirichlet convolution of a list of functions `ℕ → ℂ`. -/
def listDirichletConvC : List (ℕ → ℂ) → ℕ → ℂ
  | [] => dirichletOneC
  | f :: fs => dirichletConvC f (listDirichletConvC fs)

/-- Complex Cauchy convolution on `ℕ → ℂ`. -/
def cauchyConvC (f g : ℕ → ℂ) (e : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (e + 1), f i * g (e - i)

/-- Complex Cauchy identity (`1` at `0`, `0` elsewhere). -/
def cauchyOneC (e : ℕ) : ℂ :=
  if e = 0 then 1 else 0

/-- Iterated complex Cauchy convolution. -/
def listCauchyConvC : List (ℕ → ℂ) → ℕ → ℂ
  | [] => cauchyOneC
  | f :: fs => cauchyConvC f (listCauchyConvC fs)

/-- Multiplicativity for complex arithmetic functions `ℕ → ℂ`. -/
structure IsMultC (f : ℕ → ℂ) : Prop where
  one : f 1 = 1
  mul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n

lemma dirichletConvC_comm (f g : ℕ → ℂ) (n : ℕ) :
    dirichletConvC f g n = dirichletConvC g f n := by
  unfold dirichletConvC
  refine Finset.sum_nbij (fun d => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    have hmem := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmem.1, hmem.2⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.mem_divisors.mp (Finset.mem_coe.mp hd₁)
    have h2 := Nat.mem_divisors.mp (Finset.mem_coe.mp hd₂)
    have hn : 0 < n := Nat.pos_of_ne_zero h1.2
    have hmul1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' h1.1
    have hmul2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' h2.1
    dsimp only at heq
    rw [heq] at hmul1
    have hd2pos : 0 < n / d₂ := Nat.div_pos (Nat.le_of_dvd hn h2.1) (Nat.pos_of_dvd_of_pos h2.1 hn)
    exact Nat.eq_of_mul_eq_mul_right hd2pos (hmul1.trans hmul2.symm)
  · intro b hb
    have hmem := Nat.mem_divisors.mp (Finset.mem_coe.mp hb)
    refine ⟨n / b, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hmem.1, hmem.2⟩), ?_⟩
    exact Nat.div_div_self hmem.1 hmem.2
  · intro d hd
    have hmem := Nat.mem_divisors.mp hd
    rw [Nat.div_div_self hmem.1 hmem.2, mul_comm]

lemma dirichletConvC_one_left (f : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    dirichletConvC dirichletOneC f n = f n := by
  unfold dirichletConvC dirichletOneC
  rw [Finset.sum_eq_single 1]
  · simp
  · intro d _ hd; simp [hd]
  · intro h1; exfalso; exact h1 (Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩)

lemma dirichletConvC_one_right (f : ℕ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    dirichletConvC f dirichletOneC n = f n := by
  rw [dirichletConvC_comm, dirichletConvC_one_left f hn]

lemma dirichletConvC_one (f g : ℕ → ℂ) : dirichletConvC f g 1 = f 1 * g 1 := by
  simp [dirichletConvC]

lemma dirichletConvC_prime {f g : ℕ → ℂ} (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    {q : ℕ} (hq : q.Prime) :
    dirichletConvC f g q = f q + g q := by
  unfold dirichletConvC
  rw [hq.divisors, Finset.sum_pair hq.ne_one.symm]
  simp [Nat.div_self hq.pos, hf1, hg1, add_comm]

lemma dirichletConvC_prime_pow (f g : ℕ → ℂ) {q : ℕ} (hq : q.Prime) (e : ℕ) :
    dirichletConvC f g (q ^ e) =
      cauchyConvC (fun i => f (q ^ i)) (fun i => g (q ^ i)) e := by
  unfold dirichletConvC cauchyConvC
  rw [Nat.divisors_prime_pow hq, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hi_le hq.pos]

lemma isMultC_one : IsMultC dirichletOneC := by
  refine ⟨by simp [dirichletOneC], fun m n _ => ?_⟩
  unfold dirichletOneC
  by_cases hm : m = 1 <;> by_cases hn : n = 1
  · simp [hm, hn]
  · simp [hm, hn]
  · simp [hm, hn]
  · have hne : m * n ≠ 1 := fun h => hm (Nat.eq_one_of_mul_eq_one_right h)
    simp [hm, hn, hne]

lemma isMultC_dirichletConvC {f g : ℕ → ℂ} (hf : IsMultC f) (hg : IsMultC g) :
    IsMultC (dirichletConvC f g) := by
  refine ⟨by rw [dirichletConvC_one, hf.one, hg.one, mul_one], fun m n hcop => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · simp [dirichletConvC]
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp [dirichletConvC]
  unfold dirichletConvC
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij (fun d => (Nat.gcd d m, Nat.gcd d n)) ?_ ?_ ?_ ?_
  · intro d hd
    have hmem := Nat.mem_divisors.mp hd
    exact Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d m, hmpos.ne'⟩,
       Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d n, hnpos.ne'⟩⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 := Nat.mem_divisors.mp (Finset.mem_coe.mp hd₁)
    have h2 := Nat.mem_divisors.mp (Finset.mem_coe.mp hd₂)
    dsimp only at heq
    have hg1 : Nat.gcd d₁ m = Nat.gcd d₂ m := congrArg Prod.fst heq
    have hg2 : Nat.gcd d₁ n = Nat.gcd d₂ n := congrArg Prod.snd heq
    have hd1 : d₁ = Nat.gcd d₁ m * Nat.gcd d₁ n := by
      have hmul : Nat.gcd d₁ (m * n) = Nat.gcd d₁ m * Nat.gcd d₁ n :=
        hcop.gcd_mul d₁
      rw [Nat.gcd_eq_left h1.1] at hmul
      exact hmul
    have hd2 : d₂ = Nat.gcd d₂ m * Nat.gcd d₂ n := by
      have hmul : Nat.gcd d₂ (m * n) = Nat.gcd d₂ m * Nat.gcd d₂ n :=
        hcop.gcd_mul d₂
      rw [Nat.gcd_eq_left h2.1] at hmul
      exact hmul
    rw [hd1, hd2, hg1, hg2]
  · intro p hp
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp) with ⟨h1, h2⟩
    have hd1 := (Nat.mem_divisors.mp h1).1
    have hd2 := (Nat.mem_divisors.mp h2).1
    refine ⟨p.1 * p.2, Finset.mem_coe.mpr (Nat.mem_divisors.mpr
      ⟨mul_dvd_mul hd1 hd2, (Nat.mul_pos hmpos hnpos).ne'⟩), ?_⟩
    have hcop12 : Nat.Coprime p.1 p.2 := hcop.coprime_dvd_left hd1 |>.coprime_dvd_right hd2
    have hcop_p2_m : Nat.Coprime p.2 m := (hcop.coprime_dvd_right hd2).symm
    have hcop_p1_n : Nat.Coprime p.1 n := hcop.coprime_dvd_left hd1
    dsimp only
    ext
    · rw [Nat.Coprime.gcd_mul_right_cancel p.1 hcop_p2_m, Nat.gcd_eq_left hd1]
    · rw [Nat.Coprime.gcd_mul_left_cancel p.2 hcop_p1_n, Nat.gcd_eq_left hd2]
  · intro d hd
    have hmem := Nat.mem_divisors.mp hd
    set d₁ := Nat.gcd d m
    set d₂ := Nat.gcd d n
    have hd1 : d₁ ∣ m := Nat.gcd_dvd_right d m
    have hd2 : d₂ ∣ n := Nat.gcd_dvd_right d n
    have hd_eq : d = d₁ * d₂ := by
      have hmul : Nat.gcd d (m * n) = d₁ * d₂ := hcop.gcd_mul d
      rwa [Nat.gcd_eq_left hmem.1] at hmul
    have hcop_d : Nat.Coprime d₁ d₂ := (hcop.coprime_dvd_left hd1).coprime_dvd_right hd2
    have hcop_q : Nat.Coprime (m / d₁) (n / d₂) :=
      (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd1)).coprime_dvd_right (Nat.div_dvd_of_dvd hd2)
    have hdiv_eq : m * n / d = (m / d₁) * (n / d₂) := by
      rw [hd_eq, Nat.mul_div_mul_comm hd1 hd2]
    rw [hdiv_eq, hd_eq, hf.mul _ _ hcop_d, hg.mul _ _ hcop_q]
    ring

lemma isMultC_listDirichletConvC (L : List (ℕ → ℂ)) (hL : ∀ f ∈ L, IsMultC f) :
    IsMultC (listDirichletConvC L) := by
  induction L with
  | nil => exact isMultC_one
  | cons f fs ih =>
    exact isMultC_dirichletConvC (hL f (List.mem_cons_self ..))
      (ih fun g hg => hL g (List.mem_cons_of_mem _ hg))

lemma listDirichletConvC_one (L : List (ℕ → ℂ)) (hL : ∀ f ∈ L, f 1 = 1) :
    listDirichletConvC L 1 = 1 := by
  induction L with
  | nil => simp [listDirichletConvC, dirichletOneC]
  | cons g gs ih =>
    simp only [listDirichletConvC, dirichletConvC_one]
    rw [hL g (List.mem_cons_self ..), ih (fun h hh => hL h (List.mem_cons_of_mem _ hh)), mul_one]

lemma listDirichletConvC_prime (L : List (ℕ → ℂ)) (hL : ∀ f ∈ L, f 1 = 1)
    {q : ℕ} (hq : q.Prime) :
    listDirichletConvC L q = (L.map fun f => f q).sum := by
  induction L with
  | nil =>
    simp [listDirichletConvC, dirichletOneC, hq.ne_one]
  | cons f fs ih =>
    have hfs1 : listDirichletConvC fs 1 = 1 :=
      listDirichletConvC_one fs fun g hg => hL g (List.mem_cons_of_mem _ hg)
    simp only [listDirichletConvC, List.map_cons, List.sum_cons]
    rw [dirichletConvC_prime (hL f (List.mem_cons_self ..)) hfs1 hq,
        ih (fun g hg => hL g (List.mem_cons_of_mem _ hg))]

lemma listDirichletConvC_prime_pow (L : List (ℕ → ℂ)) {q : ℕ} (hq : q.Prime) (e : ℕ) :
    listDirichletConvC L (q ^ e) =
      listCauchyConvC (L.map fun f i => f (q ^ i)) e := by
  induction L generalizing e with
  | nil =>
    simp only [listDirichletConvC, List.map_nil, listCauchyConvC, dirichletOneC, cauchyOneC]
    by_cases he : e = 0
    · simp [he]
    · simp [he, hq.ne_one]
  | cons f fs ih =>
    simp only [listDirichletConvC, List.map_cons, listCauchyConvC]
    rw [dirichletConvC_prime_pow _ _ hq]
    unfold cauchyConvC
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [ih]

lemma cauchyConvC_comm (f g : ℕ → ℂ) (e : ℕ) : cauchyConvC f g e = cauchyConvC g f e := by
  unfold cauchyConvC
  rw [← Finset.sum_range_reflect (fun i => g i * f (e - i)) (e + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : e + 1 - 1 - i = e - i := by omega
  have h2 : e - (e - i) = i := by omega
  rw [h1, h2, mul_comm]

lemma cauchyConvC_one_left (f : ℕ → ℂ) (e : ℕ) : cauchyConvC cauchyOneC f e = f e := by
  unfold cauchyConvC cauchyOneC
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos e))

lemma cauchyConvC_one_right (f : ℕ → ℂ) (e : ℕ) : cauchyConvC f cauchyOneC e = f e := by
  rw [cauchyConvC_comm, cauchyConvC_one_left]

lemma cauchyConvC_assoc (f g h : ℕ → ℂ) (e : ℕ) :
    cauchyConvC (cauchyConvC f g) h e = cauchyConvC f (cauchyConvC g h) e := by
  unfold cauchyConvC
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  let S₁ := (Finset.range (e + 1)).sigma fun a => Finset.range (a + 1)
  let S₂ := (Finset.range (e + 1)).sigma fun i => Finset.range (e - i + 1)
  have h1 :
      (∑ x ∈ Finset.range (e + 1), ∑ i ∈ Finset.range (x + 1), f i * g (x - i) * h (e - x)) =
        ∑ p ∈ S₁, f p.2 * g (p.1 - p.2) * h (e - p.1) := by
    rw [Finset.sum_sigma']
  have h2 :
      (∑ x ∈ Finset.range (e + 1), ∑ i ∈ Finset.range (e - x + 1), f x * (g i * h (e - x - i))) =
        ∑ q ∈ S₂, f q.1 * (g q.2 * h (e - q.1 - q.2)) := by
    rw [Finset.sum_sigma']
  rw [h1, h2]
  refine Finset.sum_nbij
    (fun p : Σ _ : ℕ, ℕ => (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S₁, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
      have := congrArg Sigma.snd heq
      simpa using this
    exact Sigma.ext (by omega) (by simp [h2])
  · intro q hq
    simp only [S₂, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
    · simp only [S₁, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      omega
    · exact Sigma.ext rfl (by simp)
  · intro p hp
    simp only [S₁, Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : e - p.2 - (p.1 - p.2) = e - p.1 := by omega
    rw [hsub, mul_assoc]

lemma cauchy_inv_uniqueC {f h h' : ℕ → ℂ}
    (hh : ∀ e, cauchyConvC f h e = cauchyOneC e)
    (hh' : ∀ e, cauchyConvC f h' e = cauchyOneC e) :
    ∀ e, h e = h' e := by
  intro e
  have h1 : cauchyConvC h (cauchyConvC f h') e = h e := by
    rw [show cauchyConvC f h' = cauchyOneC from funext hh', cauchyConvC_one_right]
  have h2 : cauchyConvC (cauchyConvC h f) h' e = h' e := by
    rw [show cauchyConvC h f = cauchyOneC from funext fun k => by rw [cauchyConvC_comm, hh],
        cauchyConvC_one_left]
  rw [← h1, ← cauchyConvC_assoc, h2]

/-- Coercion from real Cauchy convolution to complex Cauchy convolution. -/
lemma cauchyConv_ofReal (f g : ℕ → ℝ) (e : ℕ) :
    ((cauchyConv f g e : ℝ) : ℂ) = cauchyConvC (fun i => (f i : ℂ)) (fun i => (g i : ℂ)) e := by
  unfold cauchyConv cauchyConvC
  push_cast
  rfl

lemma cauchyOne_ofReal (e : ℕ) : ((cauchyOne e : ℝ) : ℂ) = cauchyOneC e := by
  unfold cauchyOne cauchyOneC
  split_ifs <;> simp

/-- Polynomial coefficient product equals Cauchy convolution of coefficients. -/
lemma coeff_mul_eq_cauchyConvC (P Q : Polynomial ℂ) (e : ℕ) :
    (P * Q).coeff e = cauchyConvC P.coeff Q.coeff e := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j) e]
  rfl

/-- Coefficient of `(1 - C z * X)` is the elementary linear factor. -/
lemma coeff_one_sub_C_mul_X (z : ℂ) (e : ℕ) :
    (1 - Polynomial.C z * Polynomial.X).coeff e =
      if e = 0 then 1 else if e = 1 then -z else 0 := by
  rcases e with _ | _ | e
  · simp [Polynomial.coeff_one]
  · simp [Polynomial.coeff_one]
  · simp [Polynomial.coeff_one]

/-- Geometric series `i ↦ z ^ i` is the Cauchy inverse of `coeff (1 - C z * X)`. -/
lemma cauchyConvC_pow_one_sub_C_mul_X (z : ℂ) (e : ℕ) :
    cauchyConvC (fun i => z ^ i) (1 - Polynomial.C z * Polynomial.X).coeff e = cauchyOneC e := by
  unfold cauchyConvC cauchyOneC
  rcases e with _ | e
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hrest : ∑ i ∈ Finset.range e,
        z ^ i * (1 - Polynomial.C z * Polynomial.X).coeff (e + 1 - i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt : i < e := Finset.mem_range.mp hi
      have hge2 : 2 ≤ e + 1 - i := by omega
      rw [coeff_one_sub_C_mul_X]
      have h0 : e + 1 - i ≠ 0 := by omega
      have h1 : e + 1 - i ≠ 1 := by omega
      simp [h0, h1]
    rw [hrest, zero_add]
    have hsub1 : e + 1 - e = 1 := by omega
    have hsub0 : e + 1 - (e + 1) = 0 := by omega
    rw [hsub1, hsub0, coeff_one_sub_C_mul_X, coeff_one_sub_C_mul_X]
    simp [pow_succ]

/-- Product of `1 - C (f i) * X` has Cauchy inverse equal to `listCauchyConvC (L.map (f · ^ ·))`. -/
lemma cauchyConvC_list_pow_prod_poly {ι : Type*} (L : List ι) (v : ι → ℂ) (e : ℕ) :
    cauchyConvC (listCauchyConvC (L.map fun i k => v i ^ k))
      ((L.map fun i => 1 - Polynomial.C (v i) * Polynomial.X).prod).coeff e = cauchyOneC e := by
  induction L generalizing e with
  | nil =>
    simp only [List.map_nil, listCauchyConvC, List.prod_nil]
    rw [cauchyConvC_one_left]
    unfold cauchyOneC
    rcases e with _ | e <;> simp [Polynomial.coeff_one]
  | cons i is ih =>
    simp only [List.map_cons, listCauchyConvC, List.prod_cons]
    let A : ℕ → ℂ := fun k => v i ^ k
    let B : ℕ → ℂ := listCauchyConvC (is.map fun j k => v j ^ k)
    let C : ℕ → ℂ := (1 - Polynomial.C (v i) * Polynomial.X).coeff
    let D : ℕ → ℂ := ((is.map fun j => 1 - Polynomial.C (v j) * Polynomial.X).prod).coeff
    have hcoeff :
        ((1 - Polynomial.C (v i) * Polynomial.X) *
          (is.map fun j => 1 - Polynomial.C (v j) * Polynomial.X).prod).coeff =
        cauchyConvC C D := funext (coeff_mul_eq_cauchyConvC _ _)
    rw [hcoeff]
    change cauchyConvC (cauchyConvC A B) (cauchyConvC C D) e = cauchyOneC e
    have hAC : cauchyConvC A C = cauchyOneC := funext (cauchyConvC_pow_one_sub_C_mul_X (v i))
    have hBD : ∀ k, cauchyConvC B D k = cauchyOneC k := ih
    have hcomm : cauchyConvC B C = cauchyConvC C B := funext (cauchyConvC_comm B C)
    calc
      cauchyConvC (cauchyConvC A B) (cauchyConvC C D) e
          = cauchyConvC A (cauchyConvC B (cauchyConvC C D)) e := cauchyConvC_assoc A B _ e
      _ = cauchyConvC A (cauchyConvC (cauchyConvC B C) D) e := by
            congr 1; exact funext fun k => (cauchyConvC_assoc B C D k).symm
      _ = cauchyConvC A (cauchyConvC (cauchyConvC C B) D) e := by rw [hcomm]
      _ = cauchyConvC A (cauchyConvC C (cauchyConvC B D)) e := by
            congr 1; exact funext fun k => cauchyConvC_assoc C B D k
      _ = cauchyConvC (cauchyConvC A C) (cauchyConvC B D) e := (cauchyConvC_assoc A C _ e).symm
      _ = cauchyConvC cauchyOneC (cauchyConvC B D) e := by rw [hAC]
      _ = cauchyConvC B D e := cauchyConvC_one_left _ e
      _ = cauchyOneC e := hBD e

/-- Coefficient of `(1 - X^f)^k` equals `eulerPoly (List.replicate k f)`. -/
lemma coeff_one_sub_X_pow_pow (f k e : ℕ) (hf : 1 ≤ f) :
    (((1 : Polynomial ℂ) - Polynomial.X ^ f) ^ k).coeff e =
      (eulerPoly (List.replicate k f) e : ℂ) := by
  induction k generalizing e with
  | zero =>
    simp only [pow_zero, List.replicate_zero, eulerPoly, List.map_nil, listCauchyConv, cauchyOne]
    rcases e with _ | e <;> simp [Polynomial.coeff_one]
  | succ k ih =>
    rw [pow_succ', List.replicate_succ, eulerPoly, List.map_cons, listCauchyConv]
    rw [coeff_mul_eq_cauchyConvC, cauchyConv_ofReal]
    unfold cauchyConvC
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih (e - i)]
    congr 1
    -- `((1 - X^f) : Polynomial ℂ).coeff i = eulerFactor f i`
    unfold eulerFactor
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]
    have hf0 : f ≠ 0 := by omega
    by_cases h0 : i = 0
    · simp [h0, hf0.symm]
    · by_cases hif : i = f
      · simp [hif, hf0]
      · simp [h0, hif]

/-- Nonnegative real Cauchy inverse of `eulerFactor k` (`k ≥ 1`): `e ↦ if k ∣ e then 1 else 0`. -/
def invEulerFactor (k e : ℕ) : ℝ :=
  if k ∣ e then 1 else 0

/-- Nonnegative real Cauchy inverse of `eulerPoly ks`. -/
def invEulerPoly (ks : List ℕ) : ℕ → ℝ :=
  listCauchyConv (ks.map invEulerFactor)

lemma cauchyConv_nonneg {f g : ℕ → ℝ} (hf : ∀ e, 0 ≤ f e) (hg : ∀ e, 0 ≤ g e) (e : ℕ) :
    0 ≤ cauchyConv f g e :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (hg (e - i))

lemma invEulerPoly_nonneg (ks : List ℕ) (e : ℕ) : 0 ≤ invEulerPoly ks e := by
  induction ks generalizing e with
  | nil =>
    simp only [invEulerPoly, List.map_nil, listCauchyConv, cauchyOne]
    split_ifs <;> norm_num
  | cons k ks ih =>
    unfold invEulerPoly at ih ⊢
    simp only [List.map_cons, listCauchyConv]
    exact cauchyConv_nonneg (fun i => by unfold invEulerFactor; split_ifs <;> norm_num) ih e

lemma cauchyConv_invEulerFactor_eulerFactor {k : ℕ} (hk : 1 ≤ k) (e : ℕ) :
    cauchyConv (invEulerFactor k) (eulerFactor k) e = cauchyOne e := by
  unfold cauchyConv cauchyOne
  by_cases he : e < k
  · rw [Finset.sum_eq_single e]
    · simp only [Nat.sub_self, eulerFactor, ↓reduceIte, mul_one, invEulerFactor]
      by_cases he0 : e = 0
      · simp [he0]
      · have hndvd : ¬ k ∣ e := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero he0) he
        simp [he0, hndvd]
    · intro i hi hne
      have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h0 : e - i ≠ 0 := by omega
      have hk' : e - i ≠ k := by omega
      simp [eulerFactor, h0, hk']
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self e))
  · push Not at he
    have he0 : e ≠ 0 := by omega
    have hsub : ({e - k, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_range.mpr (by omega)
    rw [← Finset.sum_subset hsub (fun i hi hnot => by
      have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne1 : i ≠ e := fun h => hnot (by simp [h])
      have hne2 : i ≠ e - k := fun h => hnot (by simp [h])
      have h0 : e - i ≠ 0 := by omega
      have hk' : e - i ≠ k := by omega
      simp [eulerFactor, h0, hk'])]
    have hpair : e - k ≠ e := by omega
    rw [Finset.sum_pair hpair]
    have hsubk : e - (e - k) = k := by omega
    have hsub0 : e - e = 0 := Nat.sub_self e
    have hk0 : k ≠ 0 := by omega
    rw [hsubk, hsub0]
    simp only [eulerFactor, ↓reduceIte, hk0, mul_neg, mul_one, he0, invEulerFactor]
    have hdvd_iff : k ∣ e - k ↔ k ∣ e := by
      constructor
      · intro h
        have : e = (e - k) + k := by omega
        rw [this]
        exact dvd_add h (dvd_refl k)
      · intro h
        exact Nat.dvd_sub h (dvd_refl k)
    by_cases hd : k ∣ e
    · simp [hd, hdvd_iff.mpr hd]
    · simp [hd, mt hdvd_iff.mp hd]

lemma cauchyConv_invEulerPoly_eulerPoly (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k) (e : ℕ) :
    cauchyConv (invEulerPoly ks) (eulerPoly ks) e = cauchyOne e := by
  have h := listCauchyConv_eulerPoly ks invEulerFactor (fun k => [k]) (fun k hk i => by
    have hk1 := hks k hk
    have heul : eulerPoly [k] = eulerFactor k := funext fun j => by
      simp [eulerPoly, listCauchyConv, cauchyConv_one_right]
    rw [heul]
    exact cauchyConv_invEulerFactor_eulerFactor hk1 i) e
  have hflat : ks.flatMap (fun k => [k]) = ks := by
    induction ks with
    | nil => simp
    | cons k ks ih => simp [List.flatMap_cons]
  rw [hflat] at h
  exact h

/-! ## 2. Exact Dirichlet-character product polynomial `∏_χ (1 - χ(u) X) = (1 - X^f)^{φ(m)/f}` -/

/-- For every unit `u : (ZMod m)ˣ` of order `f = orderOf u`, the character product polynomial
satisfies `∏_{χ : DirichletCharacter ℂ m} (1 - C (χ u) * X) = (1 - X^f)^{φ(m)/f}`. -/
theorem prod_one_sub_char_X {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) :
    ∏ χ : DirichletCharacter ℂ m, (1 - Polynomial.C (χ u) * Polynomial.X) =
      (1 - Polynomial.X ^ orderOf u) ^ (m.totient / orderOf u) := by
  set f := orderOf u
  have hf_pos : 0 < f := orderOf_pos u
  -- Evaluation homomorphism `ev : DirichletCharacter ℂ m →* ℂˣ`.
  have hne0 : ∀ χ : DirichletCharacter ℂ m, χ u ≠ 0 := fun χ h => by
    have h1 := χ.unit_norm_eq_one u
    rw [h, norm_zero] at h1
    norm_num at h1
  let ev : DirichletCharacter ℂ m →* ℂˣ :=
    { toFun := fun χ => Units.mk0 (χ u) (hne0 χ)
      map_one' := by ext; simp
      map_mul' := fun χ₁ χ₂ => by ext; simp }
  let H : Subgroup ℂˣ := ev.range
  have hH_fin : Finite H := Set.finite_range ev
  let : Fintype H := Fintype.ofFinite H
  -- Every `z ∈ H` satisfies `z ^ f = 1`.
  have hH_pow : ∀ z : H, (z.1 : ℂ) ^ f = 1 := by
    rintro ⟨_, χ, rfl⟩
    change (χ u) ^ f = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
  -- `Fintype.card H ≤ f` since `H` embeds into roots of `X^f - 1`.
  have hP_deg : (Polynomial.X ^ f - (1 : Polynomial ℂ)).natDegree = f := by
    simpa only [map_one] using Polynomial.natDegree_X_pow_sub_C (n := f) (r := (1 : ℂ))
  have hH_le : Fintype.card H ≤ f := by
    let P : Polynomial ℂ := Polynomial.X ^ f - 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [show P.natDegree = f from hP_deg, Polynomial.natDegree_zero] at hdeg
      omega
    let S : Finset ℂ := Finset.univ.image (fun z : H => (z.1 : ℂ))
    have hS_card : S.card = Fintype.card H := by
      rw [Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (Units.ext hab)),
          Finset.card_univ]
    have hS_sub : S.val ⊆ P.roots := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hH_pow w, sub_self]
    have hle_roots : S.card ≤ P.roots.card :=
      Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr hS_sub)
    have hroots_le : P.roots.card ≤ f :=
      (Polynomial.card_roots' P).trans (by rw [show P.natDegree = f from hP_deg])
    omega
  -- `f ≤ Fintype.card H`: if `r = |H|`, then `z^r = 1` for all `z ∈ H`, so `χ(u^r) = 1` for all `χ`,
  -- hence `u^r = 1` by `DirichletCharacter.sum_characters_eq`!
  have hH_ge : f ≤ Fintype.card H := by
    set r := Fintype.card H
    have hr_pos : 0 < r := Fintype.card_pos
    have hall : ∀ χ : DirichletCharacter ℂ m, χ (u ^ r : (ZMod m)ˣ) = 1 := by
      intro χ
      have h1 : (⟨ev χ, ⟨χ, rfl⟩⟩ : H) ^ r = 1 := pow_card_eq_one
      have h2 : (ev χ : ℂˣ) ^ r = 1 := congrArg Subtype.val h1
      have h3 : (χ u) ^ r = 1 := congrArg Units.val h2
      rw [Units.val_pow_eq_pow_val, map_pow]
      exact h3
    have hsum := DirichletCharacter.sum_characters_eq ℂ ((u ^ r : (ZMod m)ˣ) : ZMod m)
    have hsum_val : ∑ χ : DirichletCharacter ℂ m, χ ((u ^ r : (ZMod m)ˣ) : ZMod m) =
        (m.totient : ℂ) := by
      simp_rw [hall]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m]
    have hm_tot_pos : 0 < m.totient := Nat.totient_pos.mpr (NeZero.pos m)
    have hur1 : ((u ^ r : (ZMod m)ˣ) : ZMod m) = 1 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hsum
      rw [hsum] at hsum_val
      have : (m.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_tot_pos.ne'
      exact this hsum_val.symm
    have hu_eq : u ^ r = 1 := Units.ext hur1
    exact Nat.le_of_dvd hr_pos (orderOf_dvd_of_pow_eq_one hu_eq)
  have hH_card : Fintype.card H = f := le_antisymm hH_le hH_ge
  -- Therefore `∏_{z ∈ H} (X - C z) = X^f - 1`.
  have hprod_X_sub : ∏ z : H, (Polynomial.X - Polynomial.C (z.1 : ℂ)) = Polynomial.X ^ f - 1 := by
    let P : Polynomial ℂ := Polynomial.X ^ f - 1
    have hP_monic : P.Monic := Polynomial.monic_X_pow_sub_C 1 hf_pos.ne'
    let S : Finset ℂ := Finset.univ.image (fun z : H => (z.1 : ℂ))
    have hS_inj : Function.Injective (fun z : H => (z.1 : ℂ)) :=
      fun a b hab => Subtype.ext (Units.ext hab)
    have hS_card : S.card = f := by
      rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, hH_card]
    have hS_sub : S.val ≤ P.roots := by
      refine (Multiset.le_iff_subset S.nodup).mpr fun z hz => ?_
      rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
      rw [Polynomial.mem_roots hP_monic.ne_zero, Polynomial.IsRoot, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hH_pow w, sub_self]
    have hP_roots_eq : P.roots = S.val := by
      symm
      refine Multiset.eq_of_le_of_card_le hS_sub ?_
      calc
        P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
        _ = f := hP_deg
        _ = S.val.card := hS_card.symm
    have hprod_eq : (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod = P :=
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP_monic (by
        rw [hP_roots_eq, show S.val.card = S.card from rfl, hS_card, show P.natDegree = f from hP_deg])
    rw [hP_roots_eq] at hprod_eq
    have hfin : (S.val.map fun a => Polynomial.X - Polynomial.C a).prod =
        ∏ z : H, (Polynomial.X - Polynomial.C (z.1 : ℂ)) := by
      change ∏ a ∈ S, (Polynomial.X - Polynomial.C a) = _
      exact Finset.prod_image (fun a _ b _ hab => hS_inj hab)
    rw [← hfin, hprod_eq]
  -- Deduce `∏_{z ∈ H} (1 - C z * X) = 1 - X^f` via `1 - C z * X = (- C z) * (X - C z⁻¹)`.
  have hprod_one_sub : ∏ z : H, (1 - Polynomial.C (z.1 : ℂ) * Polynomial.X) =
      1 - Polynomial.X ^ f := by
    have hfac : ∀ z : H,
        (1 - Polynomial.C (z.1 : ℂ) * Polynomial.X) =
          Polynomial.C (-(z.1 : ℂ)) * (Polynomial.X - Polynomial.C ((z⁻¹).1 : ℂ)) := by
      intro z
      have hmul : (z.1 : ℂ) * ((z⁻¹).1 : ℂ) = 1 := by
        exact_mod_cast (Units.mul_inv z.1)
      calc
        1 - Polynomial.C (z.1 : ℂ) * Polynomial.X
            = Polynomial.C ((z.1 : ℂ) * ((z⁻¹).1 : ℂ)) - Polynomial.C (z.1 : ℂ) * Polynomial.X := by
              rw [hmul, map_one]
        _ = Polynomial.C (-(z.1 : ℂ)) * (Polynomial.X - Polynomial.C ((z⁻¹).1 : ℂ)) := by
              rw [map_neg, map_mul]; ring
    have hinv_prod : ∏ z : H, (Polynomial.X - Polynomial.C ((z⁻¹).1 : ℂ)) =
        ∏ z : H, (Polynomial.X - Polynomial.C (z.1 : ℂ)) :=
      Fintype.prod_bijective (fun z : H => z⁻¹) inv_bijective _ _ (fun _ => rfl)
    have h1 : ∏ z : H, (1 - Polynomial.C (z.1 : ℂ) * Polynomial.X) =
        Polynomial.C (∏ z : H, (-(z.1 : ℂ))) * (Polynomial.X ^ f - 1) := by
      calc
        ∏ z : H, (1 - Polynomial.C (z.1 : ℂ) * Polynomial.X)
            = ∏ z : H, (Polynomial.C (-(z.1 : ℂ)) * (Polynomial.X - Polynomial.C ((z⁻¹).1 : ℂ))) :=
              Finset.prod_congr rfl fun z _ => hfac z
        _ = (∏ z : H, Polynomial.C (-(z.1 : ℂ))) *
            (∏ z : H, (Polynomial.X - Polynomial.C ((z⁻¹).1 : ℂ))) := Finset.prod_mul_distrib
        _ = Polynomial.C (∏ z : H, (-(z.1 : ℂ))) * (Polynomial.X ^ f - 1) := by
              rw [← map_prod, hinv_prod, hprod_X_sub]
    -- Evaluate `h1` at `0` to get `∏ z, -(z : ℂ) = -1`.
    have hev0 := congrArg (Polynomial.eval 0) h1
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, mul_zero, sub_zero, Finset.prod_const_one,
      Polynomial.eval_pow, zero_pow hf_pos.ne', zero_sub, mul_neg_one] at hev0
    have hconst : (∏ z : H, (-(z.1 : ℂ))) = -1 := by linear_combination hev0
    rw [h1, hconst, map_neg, map_one]
    ring
  -- Group `∏_χ (1 - C (χ u) * X)` by fibers of `ev : DirichletCharacter ℂ m →* H`.
  let evH : DirichletCharacter ℂ m →* H := ev.rangeRestrict
  have hfib_card : ∀ z : H, (Finset.univ.filter (fun χ => evH χ = z)).card = m.totient / f := by
    intro z
    obtain ⟨χ₀, hχ₀⟩ := z.2
    have hχ₀' : evH χ₀ = z := Subtype.ext hχ₀
    -- Bijection between fiber over `z` and `evH.ker` via `χ ↦ χ₀⁻¹ * χ`.
    have hbij : (Finset.univ.filter (fun χ => evH χ = z)).card =
        (Finset.univ.filter (fun χ => evH χ = 1)).card := by
      refine Finset.card_bij (fun χ _ => χ₀⁻¹ * χ) ?_ ?_ ?_
      · intro χ hχ
        have hz : evH χ = z := (Finset.mem_filter.mp hχ).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, map_inv, hχ₀', hz,
          inv_mul_cancel]
      · intro χ₁ _ χ₂ _ h; exact mul_left_cancel h
      · intro χ hχ
        have h1 : evH χ = 1 := (Finset.mem_filter.mp hχ).2
        refine ⟨χ₀ * χ, ?_, inv_mul_cancel_left χ₀ χ⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hχ₀', h1, mul_one]
    have htot : Fintype.card (DirichletCharacter ℂ m) =
        Fintype.card H * (Finset.univ.filter (fun χ => evH χ = 1)).card := by
      have hsum : (Finset.univ : Finset (DirichletCharacter ℂ m)).card =
          ∑ w : H, (Finset.univ.filter (fun χ => evH χ = w)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := evH) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      have hconst_fib : ∀ w : H,
          (Finset.univ.filter (fun χ => evH χ = w)).card =
            (Finset.univ.filter (fun χ => evH χ = 1)).card := by
        intro w
        obtain ⟨ψ, hψ⟩ := w.2
        have hψ' : evH ψ = w := Subtype.ext hψ
        refine Finset.card_bij (fun χ _ => ψ⁻¹ * χ) ?_ ?_ ?_
        · intro χ hχ
          have hw : evH χ = w := (Finset.mem_filter.mp hχ).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, map_inv, hψ', hw,
            inv_mul_cancel]
        · intro χ₁ _ χ₂ _ h; exact mul_left_cancel h
        · intro χ hχ
          have h1 : evH χ = 1 := (Finset.mem_filter.mp hχ).2
          refine ⟨ψ * χ, ?_, inv_mul_cancel_left ψ χ⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_mul, hψ', h1, mul_one]
      rw [Finset.card_univ] at hsum
      rw [hsum]
      simp_rw [hconst_fib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m, hH_card] at htot
    rw [hbij, htot, Nat.mul_div_cancel_left _ hf_pos]
  calc
    ∏ χ : DirichletCharacter ℂ m, (1 - Polynomial.C (χ u) * Polynomial.X)
        = ∏ z : H, ∏ χ ∈ Finset.univ.filter (fun χ => evH χ = z),
            (1 - Polynomial.C (χ u) * Polynomial.X) := by
          rw [← Finset.prod_fiberwise_of_maps_to (g := evH) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
    _ = ∏ z : H, (1 - Polynomial.C (z.1 : ℂ) * Polynomial.X) ^ (m.totient / f) := by
          refine Finset.prod_congr rfl fun z _ => ?_
          have hcongr : ∀ χ ∈ Finset.univ.filter (fun χ => evH χ = z),
              1 - Polynomial.C (χ u) * Polynomial.X = 1 - Polynomial.C (z.1 : ℂ) * Polynomial.X := by
            intro χ hχ
            have hz : evH χ = z := (Finset.mem_filter.mp hχ).2
            have hval : χ u = (z.1 : ℂ) := by
              have := congrArg (fun w : H => (w.1 : ℂ)) hz
              exact this
            rw [hval]
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hfib_card z]
    _ = (∏ z : H, (1 - Polynomial.C (z.1 : ℂ) * Polynomial.X)) ^ (m.totient / f) :=
          Finset.prod_pow _ _ _
    _ = (1 - Polynomial.X ^ f) ^ (m.totient / f) := by rw [hprod_one_sub]

/-! ## 3. The cyclotomic norm-counting function `cycloNormCount m` -/

/-- List of all Dirichlet characters modulo `m`. -/
def allChars (m : ℕ) : List (DirichletCharacter ℂ m) :=
  (Finset.univ : Finset (DirichletCharacter ℂ m)).toList

/-- Complex Dirichlet convolution of all `φ(m)` Dirichlet characters modulo `m`. -/
def cycloNormCountC (m : ℕ) : ℕ → ℂ :=
  listDirichletConvC ((allChars m).map fun χ n => χ n)

/-- Real-valued cyclotomic norm-counting function `a_m(n)`. -/
def cycloNormCount (m : ℕ) (n : ℕ) : ℝ :=
  (cycloNormCountC m n).re

/-- Exact prime-power Euler polynomial identity for `cycloNormCountC m`. -/
theorem cycloNormCountC_euler_poly (m : ℕ) [NeZero m] {q : ℕ} (hq : q.Prime) :
    ∃ ks : List ℕ, (∀ k ∈ ks, 1 ≤ k) ∧ ks.sum ≤ m.totient ∧
      (∀ e : ℕ, cauchyConvC (fun i => cycloNormCountC m (q ^ i))
        (fun i => (eulerPoly ks i : ℂ)) e = cauchyOneC e) ∧
      (∀ e : ℕ, cycloNormCountC m (q ^ e) = (invEulerPoly ks e : ℂ)) := by
  by_cases hcop : Nat.Coprime q m
  · let u : (ZMod m)ˣ := ZMod.unitOfCoprime q hcop
    set f := orderOf u
    have hf_pos : 0 < f := orderOf_pos u
    have hf_dvd : f ∣ m.totient := by
      rw [← ZMod.card_units_eq_totient m, ← Nat.card_eq_fintype_card]
      exact orderOf_dvd_natCard u
    let ks : List ℕ := List.replicate (m.totient / f) f
    refine ⟨ks, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [List.mem_replicate.mp hk |>.2]
      exact hf_pos
    · simp only [ks, List.sum_replicate, smul_eq_mul]
      rw [Nat.div_mul_cancel hf_dvd]
    · have hprod_eq :
          ((allChars m).map fun χ => 1 - Polynomial.C (χ u) * Polynomial.X).prod =
            (1 - Polynomial.X ^ f) ^ (m.totient / f) := by
        have h1 : ((allChars m).map fun χ => 1 - Polynomial.C (χ u) * Polynomial.X).prod =
            ∏ χ : DirichletCharacter ℂ m, (1 - Polynomial.C (χ u) * Polynomial.X) := by
          simp [allChars]
        rw [h1]
        exact prod_one_sub_char_X u
      have hseq : (fun i => cycloNormCountC m (q ^ i)) =
          listCauchyConvC ((allChars m).map fun χ k => (χ u) ^ k) := by
        funext i
        unfold cycloNormCountC
        rw [listDirichletConvC_prime_pow _ hq i, List.map_map]
        congr 1
        refine List.map_congr_left fun χ _ => ?_
        funext k
        simp only [Function.comp_apply, Nat.cast_pow, map_pow]
        have hu : (u : ZMod m) = (q : ZMod m) := ZMod.coe_unitOfCoprime q hcop
        rw [hu]
      intro e
      rw [hseq]
      have hcoeff := cauchyConvC_list_pow_prod_poly (allChars m) (fun χ => χ u) e
      rw [hprod_eq] at hcoeff
      have hce : ∀ i, (((1 : Polynomial ℂ) - Polynomial.X ^ f) ^ (m.totient / f)).coeff i =
          (eulerPoly ks i : ℂ) :=
        fun i => coeff_one_sub_X_pow_pow f (m.totient / f) i hf_pos
      simpa only [show (((1 : Polynomial ℂ) - Polynomial.X ^ f) ^ (m.totient / f)).coeff =
        (fun i => (eulerPoly ks i : ℂ)) from funext hce] using hcoeff
    · -- Uniqueness of Cauchy inverse gives `cycloNormCountC m (q^e) = (invEulerPoly ks e : ℂ)`.
      have hks1 : ∀ k ∈ ks, 1 ≤ k := fun k hk => by
        rw [(List.mem_replicate.mp hk).2]; exact hf_pos
      have hinv1 : ∀ e, cauchyConvC (fun i => (eulerPoly ks i : ℂ))
          (fun i => cycloNormCountC m (q ^ i)) e = cauchyOneC e := by
        intro e
        rw [cauchyConvC_comm]
        have hprod_eq :
            ((allChars m).map fun χ => 1 - Polynomial.C (χ u) * Polynomial.X).prod =
              (1 - Polynomial.X ^ f) ^ (m.totient / f) := by
          have h1 : ((allChars m).map fun χ => 1 - Polynomial.C (χ u) * Polynomial.X).prod =
              ∏ χ : DirichletCharacter ℂ m, (1 - Polynomial.C (χ u) * Polynomial.X) := by
            simp [allChars]
          rw [h1]
          exact prod_one_sub_char_X u
        have hseq : (fun i => cycloNormCountC m (q ^ i)) =
            listCauchyConvC ((allChars m).map fun χ k => (χ u) ^ k) := by
          funext i
          unfold cycloNormCountC
          rw [listDirichletConvC_prime_pow _ hq i, List.map_map]
          congr 1
          refine List.map_congr_left fun χ _ => ?_
          funext k
          simp only [Function.comp_apply, Nat.cast_pow, map_pow]
          rw [ZMod.coe_unitOfCoprime q hcop]
        rw [hseq]
        have hcoeff := cauchyConvC_list_pow_prod_poly (allChars m) (fun χ => χ u) e
        rw [hprod_eq] at hcoeff
        have hce : ∀ i, (((1 : Polynomial ℂ) - Polynomial.X ^ f) ^ (m.totient / f)).coeff i =
            (eulerPoly ks i : ℂ) :=
          fun i => coeff_one_sub_X_pow_pow f (m.totient / f) i hf_pos
        simpa only [show (((1 : Polynomial ℂ) - Polynomial.X ^ f) ^ (m.totient / f)).coeff =
          (fun i => (eulerPoly ks i : ℂ)) from funext hce] using hcoeff
      have hinv2 : ∀ e, cauchyConvC (fun i => (eulerPoly ks i : ℂ))
          (fun i => (invEulerPoly ks i : ℂ)) e = cauchyOneC e := by
        intro e
        rw [cauchyConvC_comm, ← cauchyConv_ofReal, cauchyConv_invEulerPoly_eulerPoly ks hks1 e,
            cauchyOne_ofReal]
      exact cauchy_inv_uniqueC hinv1 hinv2
  · -- `¬ Nat.Coprime q m`: every `χ (q : ZMod m) = 0`, so `cycloNormCountC m (q^e) = cauchyOneC e`.
    have hnot_unit : ¬ IsUnit (q : ZMod m) := by
      intro hu
      exact hcop ((ZMod.isUnit_iff_coprime q m).mp hu)
    have hzero : ∀ χ : DirichletCharacter ℂ m, χ (q : ZMod m) = 0 :=
      fun χ => χ.map_nonunit hnot_unit
    have hseq : ∀ e, cycloNormCountC m (q ^ e) = cauchyOneC e := by
      intro e
      unfold cycloNormCountC
      rw [listDirichletConvC_prime_pow _ hq e, List.map_map]
      have hmap : ((allChars m).map ((fun (f : ℕ → ℂ) (i : ℕ) => f (q ^ i)) ∘
          fun (χ : DirichletCharacter ℂ m) (n : ℕ) => χ n)) =
          (allChars m).map (fun _ => cauchyOneC) := by
        refine List.map_congr_left fun χ _ => ?_
        funext i
        rcases i with _ | i
        · simp [cauchyOneC]
        · simp only [Function.comp_apply, Nat.cast_pow, map_pow, hzero χ, zero_pow (Nat.succ_ne_zero i),
            cauchyOneC, Nat.succ_ne_zero, ↓reduceIte]
      rw [hmap]
      have hfold : ∀ L : List (DirichletCharacter ℂ m),
          listCauchyConvC (L.map fun _ => cauchyOneC) e = cauchyOneC e := by
        intro L
        induction L generalizing e with
        | nil => simp [listCauchyConvC]
        | cons _ Ls ih =>
          simp only [List.map_cons, listCauchyConvC]
          rw [cauchyConvC_one_left, ih]
      exact hfold (allChars m)
    refine ⟨[], by simp, by simp, ?_, ?_⟩
    · intro e
      have heul : (fun i => (eulerPoly [] i : ℂ)) = cauchyOneC :=
        funext fun i => by simp [eulerPoly, listCauchyConv, cauchyOne_ofReal]
      rw [heul, cauchyConvC_one_right, hseq e]
    · intro e
      rw [hseq e]
      simp [invEulerPoly, listCauchyConv, cauchyOne_ofReal]

lemma isMultC_cycloNormCountC (m : ℕ) : IsMultC (cycloNormCountC m) := by
  refine isMultC_listDirichletConvC _ fun f hf => ?_
  rcases List.mem_map.mp hf with ⟨χ, _, rfl⟩
  exact ⟨by simp, fun a b _ => by simp [Nat.cast_mul, map_mul]⟩

/-- `cycloNormCountC m n` is a nonnegative real number for EVERY `n : ℕ`! -/
theorem cycloNormCountC_eq_ofReal_nonneg (m : ℕ) [NeZero m] (n : ℕ) :
    cycloNormCountC m n = (cycloNormCount m n : ℂ) ∧ 0 ≤ cycloNormCount m n := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · have h0 : cycloNormCountC m 0 = 0 := by
      have hne : allChars m ≠ [] := by
        intro hnil
        have h1 : (1 : DirichletCharacter ℂ m) ∈ allChars m :=
          Finset.mem_toList.mpr (Finset.mem_univ 1)
        rw [hnil] at h1
        exact List.not_mem_nil h1
      cases hL : allChars m with
      | nil => exact absurd hL hne
      | cons χ rest =>
        simp [cycloNormCountC, hL, listDirichletConvC, dirichletConvC]
    simp [cycloNormCount, h0]
  -- Strong induction on `n ≥ 1` using multiplicativity and prime-power realness.
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      have h1 : cycloNormCountC m 1 = 1 := (isMultC_cycloNormCountC m).one
      simp [cycloNormCount, h1]
    · let q := n.minFac
      have hq : q.Prime := Nat.minFac_prime hn1
      set e := n.factorization q
      have he_pos : 0 < e := by
        exact Nat.Prime.factorization_pos_of_dvd hq hnpos.ne' (Nat.minFac_dvd n)
      have hqe_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
      set k := n / q ^ e
      have hmul : q ^ e * k = n := Nat.mul_div_cancel' hqe_dvd
      have hcop : Nat.Coprime (q ^ e) k :=
        Nat.Coprime.pow_left e (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq hnpos.ne'))
      obtain ⟨ks, _, _, _, hq_eq⟩ := cycloNormCountC_euler_poly m hq
      have hqe_real : cycloNormCountC m (q ^ e) = (invEulerPoly ks e : ℂ) := hq_eq e
      have hqe_nn : 0 ≤ invEulerPoly ks e := invEulerPoly_nonneg ks e
      have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hnpos hqe_dvd) (pow_pos hq.pos e)
      have hk_lt : k < n := by
        have hqe_gt1 : 1 < q ^ e := one_lt_pow₀ hq.one_lt he_pos.ne'
        calc
          k = 1 * k := (one_mul k).symm
          _ < q ^ e * k := Nat.mul_lt_mul_of_pos_right hqe_gt1 hk_pos
          _ = n := hmul
      obtain ⟨hk_real, hk_nn⟩ := ih k hk_lt hk_pos
      have hval : cycloNormCountC m n = ((invEulerPoly ks e * cycloNormCount m k : ℝ) : ℂ) := by
        rw [← hmul, (isMultC_cycloNormCountC m).mul _ _ hcop, hqe_real, hk_real]
        push_cast
        rfl
      have hre : cycloNormCount m n = invEulerPoly ks e * cycloNormCount m k := by
        change (cycloNormCountC m n).re = _
        rw [hval, Complex.ofReal_re]
      exact ⟨by rw [hre, hval], hre ▸ mul_nonneg hqe_nn hk_nn⟩

lemma isMult_cycloNormCount (m : ℕ) [NeZero m] : IsMult (cycloNormCount m) := by
  have hzero : cycloNormCount m 0 = 0 := by
    have hne : allChars m ≠ [] := by
      intro hnil
      have h1 : (1 : DirichletCharacter ℂ m) ∈ allChars m :=
        Finset.mem_toList.mpr (Finset.mem_univ 1)
      rw [hnil] at h1
      exact List.not_mem_nil h1
    have h0 : cycloNormCountC m 0 = 0 := by
      cases hL : allChars m with
      | nil => exact absurd hL hne
      | cons χ rest =>
        simp [cycloNormCountC, hL, listDirichletConvC, dirichletConvC]
    simp [cycloNormCount, h0]
  refine ⟨hzero, by unfold cycloNormCount; rw [(isMultC_cycloNormCountC m).one]; simp,
    fun a b hcop => ?_⟩
  have ha := (cycloNormCountC_eq_ofReal_nonneg m a).1
  have hb := (cycloNormCountC_eq_ofReal_nonneg m b).1
  have hab := (isMultC_cycloNormCountC m).mul a b hcop
  change (cycloNormCountC m (a * b)).re = _
  rw [hab, ha, hb, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma cycloNormCount_nonneg (m : ℕ) [NeZero m] (n : ℕ) : 0 ≤ cycloNormCount m n :=
  (cycloNormCountC_eq_ofReal_nonneg m n).2

/-- Prime value of `cycloNormCount m` matches `if m ∣ q - 1 then φ(m) else 0` at EVERY prime `q`! -/
theorem cycloNormCount_prime (m : ℕ) [NeZero m] {q : ℕ} (hq : q.Prime) :
    cycloNormCount m q = if m ∣ q - 1 then (m.totient : ℝ) else 0 := by
  have hC : cycloNormCountC m q = ∑ χ : DirichletCharacter ℂ m, χ (q : ZMod m) := by
    unfold cycloNormCountC
    rw [listDirichletConvC_prime _ (fun f hf => by
      rcases List.mem_map.mp hf with ⟨χ, _, rfl⟩; simp) hq, List.map_map]
    simp [allChars]
  rw [DirichletCharacter.sum_characters_eq ℂ (q : ZMod m)] at hC
  have hiff : ((q : ZMod m) = 1) ↔ m ∣ q - 1 := by
    have hq1 : 1 ≤ q := hq.pos
    have hcast : ((q - 1 : ℕ) : ZMod m) = (q : ZMod m) - 1 := by
      rw [Nat.cast_sub hq1, Nat.cast_one]
    rw [← sub_eq_zero, ← hcast, ZMod.natCast_eq_zero_iff]
  unfold cycloNormCount
  rw [hC]
  by_cases h1 : (q : ZMod m) = 1
  · simp [h1, hiff.mp h1]
  · simp [h1, mt hiff.mpr h1]

/-- Real local Euler polynomial identity for `cycloNormCount m`. -/
theorem cycloNormCount_euler_poly (m : ℕ) [NeZero m] {q : ℕ} (hq : q.Prime) :
    ∃ ks : List ℕ, (∀ k ∈ ks, 1 ≤ k) ∧ ks.sum ≤ m.totient ∧
      ∀ e : ℕ, cauchyConv (fun i => cycloNormCount m (q ^ i)) (eulerPoly ks) e = cauchyOne e := by
  obtain ⟨ks, h1, h2, h3, _⟩ := cycloNormCountC_euler_poly m hq
  refine ⟨ks, h1, h2, fun e => ?_⟩
  apply Complex.ofReal_injective
  rw [cauchyConv_ofReal, cauchyOne_ofReal]
  have hfun : (fun i => (cycloNormCount m (q ^ i) : ℂ)) = (fun i => cycloNormCountC m (q ^ i)) :=
    funext fun i => (cycloNormCountC_eq_ofReal_nonneg m (q ^ i)).1.symm
  rw [hfun]
  exact h3 e

/-! ## 4. Elementary Abel summation and Dirichlet hyperbola method -/

/-- Complex partial sum `∑_{1 ≤ n ≤ ⌊x⌋₊} f n`. -/
def partialSumC (f : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n

lemma partialSumC_eq_ofReal {f : ℕ → ℂ} {g : ℕ → ℝ} (hfg : ∀ n, f n = (g n : ℂ)) (x : ℝ) :
    partialSumC f x = (partialSum g x : ℂ) := by
  unfold partialSumC partialSum
  push_cast
  refine Finset.sum_congr rfl fun n _ => hfg n

/-- Exact Dirichlet hyperbola identity for complex convolution `dirichletConvC f g`:
for `x ≥ 1` and `N = ⌊Real.sqrt x⌋₊`,
`∑_{1 ≤ n ≤ x} (f * g)(n) = ∑_{b=1}^N g(b) F(x/b) + ∑_{a=1}^N f(a) G(x/a) - F(N) G(N)`. -/
theorem partialSumC_dirichletConvC_hyperbola (f g : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) :
    let N := ⌊Real.sqrt x⌋₊
    partialSumC (dirichletConvC f g) x =
      (∑ b ∈ Finset.Icc 1 N, g b * partialSumC f (x / (b : ℝ))) +
      (∑ a ∈ Finset.Icc 1 N, f a * partialSumC g (x / (a : ℝ))) -
      partialSumC f (N : ℝ) * partialSumC g (N : ℝ) := by
  intro N
  have hx0 : 0 ≤ x := by linarith
  let M := ⌊x⌋₊
  have hfloor : ∀ a b : ℕ, 1 ≤ b → (a ≤ ⌊x / (b : ℝ)⌋₊ ↔ a * b ≤ M) := by
    intro a b hb
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    rw [Nat.le_floor_iff (div_nonneg hx0 hbpos.le), Nat.le_floor_iff hx0, le_div_iff₀ hbpos]
    norm_cast
  -- Total set `S = {(a, b) | 1 ≤ a, 1 ≤ b, a * b ≤ M}`.
  let S : Finset (ℕ × ℕ) := ((Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)).filter fun p => p.1 * p.2 ≤ M
  let S₁ : Finset (ℕ × ℕ) := S.filter fun p => p.2 ≤ N
  let S₂ : Finset (ℕ × ℕ) := S.filter fun p => p.1 ≤ N
  let S₁₂ : Finset (ℕ × ℕ) := S.filter fun p => p.1 ≤ N ∧ p.2 ≤ N
  have hN_le_M : N ≤ M := by
    refine Nat.floor_mono ?_
    exact Real.sqrt_le_iff.mpr ⟨hx0, by nlinarith⟩
  have hN_sq : N * N ≤ M := by
    have h1 : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
    have h2 : (N : ℝ) * (N : ℝ) ≤ x := by
      have := mul_le_mul h1 h1 (Nat.cast_nonneg N) (Real.sqrt_nonneg x)
      rwa [Real.mul_self_sqrt hx0] at this
    exact (Nat.le_floor_iff hx0).mpr (by exact_mod_cast h2)
  -- Every `(a, b) ∈ S` has `a ≤ N ∨ b ≤ N`.
  have hcover : S = S₁ ∪ S₂ := by
    ext p
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_contra hnot
      have hnp2 : ¬ p.2 ≤ N := fun h => hnot (Or.inl ⟨hp, h⟩)
      have hnp1 : ¬ p.1 ≤ N := fun h => hnot (Or.inr ⟨hp, h⟩)
      have ha : N + 1 ≤ p.1 := by omega
      have hb : N + 1 ≤ p.2 := by omega
      have hgt : Real.sqrt x < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
      have hmul_gt : x < ((N : ℝ) + 1) * ((N : ℝ) + 1) := by
        have := mul_lt_mul'' hgt hgt (Real.sqrt_nonneg x) (Real.sqrt_nonneg x)
        rwa [Real.mul_self_sqrt hx0] at this
      have hp_le : ((p.1 * p.2 : ℕ) : ℝ) ≤ x :=
        (Nat.cast_le.mpr (Finset.mem_filter.mp hp).2).trans (Nat.floor_le hx0)
      have ha' : (N : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast ha
      have hb' : (N : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast hb
      have hmul_le : ((N : ℝ) + 1) * ((N : ℝ) + 1) ≤ (p.1 : ℝ) * (p.2 : ℝ) :=
        mul_le_mul ha' hb' (by positivity) (by positivity)
      push_cast at hp_le
      linarith
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hinter : S₁ ∩ S₂ = S₁₂ := by
    ext p
    simp only [S₁, S₂, S₁₂, Finset.mem_inter, Finset.mem_filter]
    tauto
  -- `partialSumC (dirichletConvC f g) x = ∑ p ∈ S, f p.1 * g p.2`.
  have hLHS : partialSumC (dirichletConvC f g) x = ∑ p ∈ S, f p.1 * g p.2 := by
    unfold partialSumC dirichletConvC
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 / p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
      obtain ⟨⟨hm1, hmx⟩, hd_dvd, hm0⟩ := hp
      have hmpos : 0 < p.1 := Nat.pos_of_ne_zero hm0
      have hd1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hd_dvd hmpos
      have hq1 : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd hmpos hd_dvd) hd1
      have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hd_dvd
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hd1, (Nat.le_of_dvd hmpos hd_dvd).trans hmx⟩,
        ⟨hq1, (Nat.div_le_self p.1 p.2).trans hmx⟩⟩, hmul.le.trans hmx⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      dsimp only at heq
      have h2 : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
      have h1 : p₁.1 = p₂.1 := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq, h2]
      exact Sigma.ext h1 (by simp [h2])
    · intro q hq
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      obtain ⟨⟨⟨hq1, _⟩, ⟨hq2, _⟩⟩, hmul_le⟩ := hq
      have hpos : 0 < q.1 * q.2 := Nat.mul_pos (by omega) (by omega)
      refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hpos, hmul_le⟩, dvd_mul_right q.1 q.2, hpos.ne'⟩
      · exact Prod.ext rfl (Nat.mul_div_cancel_left q.2 (by omega))
    · intro _ _; rfl
  -- Sum over `S₁` equals `∑_{b=1}^N g b * partialSumC f (x / b)`.
  have hS₁ : ∑ p ∈ S₁, f p.1 * g p.2 = ∑ b ∈ Finset.Icc 1 N, g b * partialSumC f (x / (b : ℝ)) := by
    unfold partialSumC
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun p : ℕ × ℕ => (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S₁, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨⟨hp.1.1.2.1, hp.2⟩, ⟨hp.1.1.1.1, (hfloor p.1 p.2 hp.1.1.2.1).mpr hp.1.2⟩⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (by simpa using congrArg Sigma.snd heq) (congrArg Sigma.fst heq)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq
      have hmul_le : q.2 * q.1 ≤ M := (hfloor q.2 q.1 hq.1.1).mp hq.2.2
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [S₁, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hq.2.1, (Nat.le_mul_of_pos_right q.2 (by omega)).trans hmul_le⟩,
        ⟨hq.1.1, hq.1.2.trans hN_le_M⟩⟩, hmul_le⟩, hq.1.2⟩
    · intro p _; exact mul_comm _ _
  -- Sum over `S₂` equals `∑_{a=1}^N f a * partialSumC g (x / a)`.
  have hS₂ : ∑ p ∈ S₂, f p.1 * g p.2 = ∑ a ∈ Finset.Icc 1 N, f a * partialSumC g (x / (a : ℝ)) := by
    unfold partialSumC
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun p : ℕ × ℕ => (⟨p.1, p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S₂, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      have hba : p.2 * p.1 ≤ M := by rw [mul_comm]; exact hp.1.2
      exact ⟨⟨hp.1.1.1.1, hp.2⟩, ⟨hp.1.1.2.1, (hfloor p.2 p.1 hp.1.1.1.1).mpr hba⟩⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Sigma.fst heq) (by simpa using congrArg Sigma.snd heq)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq
      have hmul_le : q.1 * q.2 ≤ M := by rw [mul_comm]; exact (hfloor q.2 q.1 hq.1.1).mp hq.2.2
      refine ⟨(q.1, q.2), ?_, rfl⟩
      simp only [S₂, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨⟨hq.1.1, hq.1.2.trans hN_le_M⟩,
        ⟨hq.2.1, (Nat.le_mul_of_pos_left q.2 (by omega)).trans hmul_le⟩⟩, hmul_le⟩, hq.1.2⟩
    · intro _ _; rfl
  -- Sum over `S₁₂` equals `partialSumC f N * partialSumC g N`.
  have hS₁₂ : ∑ p ∈ S₁₂, f p.1 * g p.2 = partialSumC f (N : ℝ) * partialSumC g (N : ℝ) := by
    have hrect : S₁₂ = (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) := by
      ext p
      simp only [S₁₂, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, _⟩, haN, hbN⟩
        exact ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
      · rintro ⟨⟨ha1, haN⟩, ⟨hb1, hbN⟩⟩
        exact ⟨⟨⟨⟨ha1, haN.trans hN_le_M⟩, ⟨hb1, hbN.trans hN_le_M⟩⟩,
          (Nat.mul_le_mul haN hbN).trans hN_sq⟩, haN, hbN⟩
    rw [hrect, Finset.sum_product, ← Finset.sum_mul_sum]
    simp [partialSumC]
  -- Inclusion-exclusion: `∑_{S} = ∑_{S₁} + ∑_{S₂} - ∑_{S₁₂}`.
  have hunion := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := fun p => f p.1 * g p.2)
  rw [hLHS, hcover, eq_sub_of_add_eq hunion, hinter, hS₁, hS₂, hS₁₂]

/-- Bounded partial sums of a non-principal Dirichlet character `χ ≠ 1`: `‖partialSumC χ x‖ ≤ m`. -/
lemma norm_partialSumC_char_le {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1)
    (x : ℝ) :
    ‖partialSumC (fun n => χ n) x‖ ≤ (m : ℝ) := by
  unfold partialSumC
  set N := ⌊x⌋₊
  have hm_pos : 0 < m := NeZero.pos m
  -- Every complete block of length `m` sums to `0`.
  have hblock : ∀ q : ℕ, ∑ j ∈ Finset.range m, χ ((q * m + j + 1 : ℕ) : ZMod m) = 0 := by
    intro q
    have hsum_zmod : ∑ a : ZMod m, χ a = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    rw [← hsum_zmod]
    refine Finset.sum_nbij (fun j => ((q * m + j + 1 : ℕ) : ZMod m)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < m := Finset.mem_range.mp (Finset.mem_coe.mp hj₁)
      have h2 : j₂ < m := Finset.mem_range.mp (Finset.mem_coe.mp hj₂)
      dsimp only at heq
      have hcast : ((j₁ : ℕ) : ZMod m) = ((j₂ : ℕ) : ZMod m) := by
        push_cast at heq
        have hqm : ((q : ZMod m) * (m : ZMod m)) = 0 := by simp
        rw [hqm, zero_add, zero_add] at heq
        exact add_right_cancel heq
      have hmod := (ZMod.natCast_eq_natCast_iff' j₁ j₂ m).mp hcast
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    · intro a _
      let k : ℕ := (a - 1).val
      have hk : k < m := ZMod.val_lt (a - 1)
      refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), ?_⟩
      dsimp only
      push_cast
      have hqm : ((q : ZMod m) * (m : ZMod m)) = 0 := by simp
      rw [hqm, zero_add, show (k : ZMod m) = a - 1 from ZMod.natCast_zmod_val (a - 1),
          sub_add_cancel]
    · intro _ _; rfl
  -- Write `N = q * m + r` with `r < m`; the first `q` blocks cancel, leaving `r < m` terms of norm `≤ 1`.
  have hred : ∀ q r : ℕ, ∑ n ∈ Finset.Icc 1 (q * m + r), χ (n : ZMod m) =
      ∑ j ∈ Finset.range r, χ ((q * m + j + 1 : ℕ) : ZMod m) := by
    intro q
    induction q with
    | zero =>
      intro r
      simp only [zero_mul, zero_add]
      refine Finset.sum_nbij (fun n => n - 1) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        exact Finset.mem_range.mpr (by omega)
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
        dsimp only at heq
        omega
      · intro j hj
        have hjlt : j < r := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        refine ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have : n - 1 + 1 = n := by omega
        rw [this]
    | succ q ih =>
      intro r
      have hsplit : Finset.Icc 1 ((q + 1) * m + r) =
          Finset.Icc 1 (q * m + m) ∪ Finset.Icc (q * m + m + 1) ((q + 1) * m + r) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_Icc]
        have : (q + 1) * m = q * m + m := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (q * m + m))
          (Finset.Icc (q * m + m + 1) ((q + 1) * m + r)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [Finset.mem_Icc] at h1 h2
        omega
      rw [hsplit, Finset.sum_union hdisj, ih m, hblock q, zero_add]
      refine Finset.sum_nbij (fun n => n - ((q + 1) * m + 1)) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have : (q + 1) * m = q * m + m := by ring
        exact Finset.mem_range.mpr (by omega)
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
        have : (q + 1) * m = q * m + m := by ring
        dsimp only at heq
        omega
      · intro j hj
        have hjlt : j < r := Finset.mem_range.mp (Finset.mem_coe.mp hj)
        have hm_eq : (q + 1) * m = q * m + m := by ring
        refine ⟨(q + 1) * m + j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          by dsimp; omega⟩
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have hm_eq : (q + 1) * m = q * m + m := by ring
        have : (q + 1) * m + (n - ((q + 1) * m + 1)) + 1 = n := by omega
        rw [this]
  have hdiv : N = (N / m) * m + (N % m) := by
    rw [mul_comm]; exact (Nat.div_add_mod N m).symm
  rw [hdiv, hred (N / m) (N % m)]
  calc
    ‖∑ j ∈ Finset.range (N % m), χ (((N / m) * m + j + 1 : ℕ) : ZMod m)‖
        ≤ ∑ j ∈ Finset.range (N % m), ‖χ (((N / m) * m + j + 1 : ℕ) : ZMod m)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (N % m), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => χ.norm_le_one _
    _ = ((N % m : ℕ) : ℝ) := by simp
    _ ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt N hm_pos).le

/-- Quantitative Abel summation bound to `L(1, χ)` for any non-principal `χ ≠ 1`:
`‖(∑_{1 ≤ b ≤ N} χ(b) / b) - χ.LFunction 1‖ ≤ 2 * m / N` for all `N ≥ 1`. -/
theorem norm_harmonic_char_sub_LFunction_le {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ‖(∑ n ∈ Finset.Icc 1 N, χ (n : ZMod m) / (n : ℂ)) - χ.LFunction 1‖ ≤
      2 * (m : ℝ) / (N : ℝ) := by
  -- Step 1: Finite Abel tail bound for ANY real `σ ≥ 1` and `M ≥ N`.
  have hfin_tail : ∀ (σ : ℝ), 1 ≤ σ → ∀ M : ℕ, N ≤ M →
      ‖∑ n ∈ Finset.Icc (N + 1) M, χ (n : ZMod m) / (n : ℂ) ^ (σ : ℂ)‖ ≤
        2 * (m : ℝ) / (N : ℝ) := by
    intro σ hσ M hNM
    rcases eq_or_lt_of_le hNM with rfl | hlt
    · have hemp : Finset.Icc (N + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty, norm_zero]
      positivity
    -- Partial sums `S k = ∑_{1 ≤ j ≤ k} χ(j)`.
    let S : ℕ → ℂ := fun k => partialSumC (fun n => χ n) (k : ℝ)
    let w : ℕ → ℂ := fun n => (((n : ℝ) ^ (-σ) : ℝ) : ℂ)
    have hterm : ∀ n ∈ Finset.Icc (N + 1) M,
        χ (n : ZMod m) / (n : ℂ) ^ (σ : ℂ) = (S n - S (n - 1)) * w n := by
      intro n hn
      simp only [Finset.mem_Icc] at hn
      have hn_pos : 0 < n := by omega
      have hdiff : S n - S (n - 1) = χ (n : ZMod m) := by
        simp only [S, partialSumC, Nat.floor_natCast]
        have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; omega
        rw [hIcc, Finset.sum_insert hnot, add_sub_cancel_right]
      rw [hdiff]
      have hpow : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      rw [hpow, div_eq_mul_inv]
      congr 1
      dsimp [w]
      rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv]
    -- Summation by parts on `Icc (N + 1) M`.
    have hab :
        ∑ n ∈ Finset.Icc (N + 1) M, (S n - S (n - 1)) * w n =
          S M * w M - S N * w (N + 1) +
            ∑ n ∈ Finset.Icc (N + 1) (M - 1), S n * (w n - w (n + 1)) := by
      have hstep : ∀ k : ℕ, N + 1 ≤ k →
          ∑ n ∈ Finset.Icc (N + 1) k, (S n - S (n - 1)) * w n =
            S k * w k - S N * w (N + 1) +
              ∑ n ∈ Finset.Icc (N + 1) (k - 1), S n * (w n - w (n + 1)) := by
        intro k
        induction k with
        | zero => intro h; omega
        | succ k ih =>
          intro hk
          rcases eq_or_lt_of_le hk with heq | hgt
          · have hkN : k = N := by omega
            rw [hkN]
            have hemp : Finset.Icc (N + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
            rw [Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel, hemp,
                Finset.sum_empty, add_zero]
            ring
          · have hIcc : Finset.Icc (N + 1) (k + 1) = insert (k + 1) (Finset.Icc (N + 1) k) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : k + 1 ∉ Finset.Icc (N + 1) k := by simp
            have hIcc2 : Finset.Icc (N + 1) k = insert k (Finset.Icc (N + 1) (k - 1)) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot2 : k ∉ Finset.Icc (N + 1) (k - 1) := by simp; omega
            rw [hIcc, Finset.sum_insert hnot, Nat.add_sub_cancel, ih (by omega), hIcc2,
                Finset.sum_insert hnot2]
            ring
      exact hstep M (by omega)
    rw [Finset.sum_congr rfl hterm, hab]
    have hS_le : ∀ k, ‖S k‖ ≤ (m : ℝ) := fun k => norm_partialSumC_char_le hχ (k : ℝ)
    have hw_nn : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-σ) := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hw_anti : ∀ n : ℕ, 1 ≤ n → ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) := by
      intro n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (Nat.cast_nonneg _)]
      refine inv_anti₀ (Real.rpow_pos_of_pos hnpos σ) ?_
      exact Real.rpow_le_rpow hnpos.le (by exact_mod_cast (Nat.le_succ n)) (by linarith)
    have hnorm_sum :
        ‖∑ n ∈ Finset.Icc (N + 1) (M - 1), S n * (w n - w (n + 1))‖ ≤
          (m : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (-σ) - (M : ℝ) ^ (-σ)) := by
      calc
        ‖∑ n ∈ Finset.Icc (N + 1) (M - 1), S n * (w n - w (n + 1))‖
            ≤ ∑ n ∈ Finset.Icc (N + 1) (M - 1), ‖S n * (w n - w (n + 1))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc (N + 1) (M - 1),
              (m : ℝ) * ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
              refine Finset.sum_le_sum fun n hn => ?_
              simp only [Finset.mem_Icc] at hn
              rw [norm_mul]
              have hwd : ‖w n - w (n + 1)‖ = (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
                dsimp [w]
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_nonneg (sub_nonneg.mpr (hw_anti n (by omega)))]
              rw [hwd]
              exact mul_le_mul_of_nonneg_right (hS_le n) (sub_nonneg.mpr (hw_anti n (by omega)))
        _ = (m : ℝ) * ∑ n ∈ Finset.Icc (N + 1) (M - 1),
              ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) := by rw [Finset.mul_sum]
        _ = (m : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (-σ) - (M : ℝ) ^ (-σ)) := by
              congr 1
              have htele : ∀ k : ℕ, N + 1 ≤ k →
                  ∑ n ∈ Finset.Icc (N + 1) (k - 1),
                    ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) =
                    ((N + 1 : ℕ) : ℝ) ^ (-σ) - (k : ℝ) ^ (-σ) := by
                intro k
                induction k with
                | zero => intro h; omega
                | succ k ih =>
                  intro hk
                  rcases eq_or_lt_of_le hk with heq | hgt
                  · have hkN : k = N := by omega
                    rw [hkN]
                    have hemp : Finset.Icc (N + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
                    rw [Nat.add_sub_cancel, hemp, Finset.sum_empty, sub_self]
                  · have hIcc : Finset.Icc (N + 1) k = insert k (Finset.Icc (N + 1) (k - 1)) := by
                      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    have hnot : k ∉ Finset.Icc (N + 1) (k - 1) := by simp; omega
                    rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hnot, ih (by omega)]
                    ring
              exact htele M (by omega)
    have hnorm_M : ‖S M * w M‖ ≤ (m : ℝ) * (M : ℝ) ^ (-σ) := by
      rw [norm_mul]
      have hwM : ‖w M‖ = (M : ℝ) ^ (-σ) := by
        dsimp [w]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn M)]
      rw [hwM]
      exact mul_le_mul_of_nonneg_right (hS_le M) (hw_nn M)
    have hnorm_N : ‖S N * w (N + 1)‖ ≤ (m : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-σ) := by
      rw [norm_mul]
      have hwN : ‖w (N + 1)‖ = ((N + 1 : ℕ) : ℝ) ^ (-σ) := by
        dsimp [w]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn (N + 1))]
      rw [hwN]
      exact mul_le_mul_of_nonneg_right (hS_le N) (hw_nn (N + 1))
    have htri1 := norm_add_le (S M * w M - S N * w (N + 1))
      (∑ n ∈ Finset.Icc (N + 1) (M - 1), S n * (w n - w (n + 1)))
    have htri2 := norm_sub_le (S M * w M) (S N * w (N + 1))
    have hNpow_le : ((N + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 / (N : ℝ) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hN1_ge1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
      rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
      refine inv_anti₀ hNpos ?_
      calc
        (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
        _ = ((N + 1 : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((N + 1 : ℕ) : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le hN1_ge1 hσ
    have htot :
        ‖S M * w M - S N * w (N + 1) +
            ∑ n ∈ Finset.Icc (N + 1) (M - 1), S n * (w n - w (n + 1))‖ ≤
          2 * (m : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-σ) := by
      linarith
    calc
      ‖S M * w M - S N * w (N + 1) +
          ∑ n ∈ Finset.Icc (N + 1) (M - 1), S n * (w n - w (n + 1))‖
          ≤ 2 * (m : ℝ) * ((N + 1 : ℕ) : ℝ) ^ (-σ) := htot
      _ ≤ 2 * (m : ℝ) * (1 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hNpow_le (by positivity)
      _ = 2 * (m : ℝ) / (N : ℝ) := by ring
  -- Step 2: For every `σ > 1`, take `M → ∞` to bound `‖(∑_{1 ≤ n ≤ N} χ n / n^σ) - L(σ, χ)‖ ≤ 2m/N`.
  have hgt1 : ∀ (σ : ℝ), 1 < σ →
      ‖(∑ n ∈ Finset.Icc 1 N, χ (n : ZMod m) / (n : ℂ) ^ (σ : ℂ)) - χ.LFunction (σ : ℂ)‖ ≤
        2 * (m : ℝ) / (N : ℝ) := by
    intro σ hσ
    have hre : 1 < (σ : ℂ).re := by simpa using hσ
    have hL_eq : χ.LFunction (σ : ℂ) = LSeries (fun n => χ (n : ZMod m)) (σ : ℂ) :=
      DirichletCharacter.LFunction_eq_LSeries χ hre
    have hsum : Summable (LSeries.term (fun n => χ (n : ZMod m)) (σ : ℂ)) :=
      ZMod.LSeriesSummable_of_one_lt_re χ hre
    have htend : Tendsto
        (fun M : ℕ => ∑ n ∈ Finset.range (M + 1),
          LSeries.term (fun n => χ (n : ZMod m)) (σ : ℂ) n)
        atTop (𝓝 (χ.LFunction (σ : ℂ))) := by
      rw [hL_eq]
      exact (hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hdiff_tend : Tendsto
        (fun M : ℕ => ‖(∑ n ∈ Finset.Icc 1 N, χ (n : ZMod m) / (n : ℂ) ^ (σ : ℂ)) -
          ∑ n ∈ Finset.range (M + 1),
            LSeries.term (fun n => χ (n : ZMod m)) (σ : ℂ) n‖)
        atTop
        (𝓝 ‖(∑ n ∈ Finset.Icc 1 N, χ (n : ZMod m) / (n : ℂ) ^ (σ : ℂ)) - χ.LFunction (σ : ℂ)‖) :=
      (tendsto_const_nhds.sub htend).norm
    refine le_of_tendsto hdiff_tend ?_
    filter_upwards [eventually_ge_atTop N] with M hNM
    have hrange_eq :
        ∑ n ∈ Finset.range (M + 1), LSeries.term (fun n => χ (n : ZMod m)) (σ : ℂ) n =
          ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod m) / (n : ℂ) ^ (σ : ℂ) := by
      have h0 : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot0 : (0 : ℕ) ∉ Finset.Icc 1 M := by simp
      rw [h0, Finset.sum_insert hnot0, LSeries.term_zero, zero_add]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      rw [LSeries.term_of_ne_zero hn0]
    have hsplit : Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Icc (N + 1) M := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) M) := by
      rw [Finset.disjoint_left]
      intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hrange_eq, hsplit, Finset.sum_union hdisj, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]
    exact hfin_tail σ hσ.le M hNM
  -- Step 3: Let `σ → 1⁺` along `𝓝[>] (1 : ℝ)`!
  have hcont_L : Tendsto (fun σ : ℝ => χ.LFunction (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (χ.LFunction 1)) := by
    have hdiff : ContinuousAt (fun s : ℂ => χ.LFunction s) 1 :=
      (DirichletCharacter.differentiable_LFunction hχ 1).continuousAt
    have hcast : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    exact hdiff.tendsto.comp hcast
  have hcont_sum : Tendsto
      (fun σ : ℝ => ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod m) / (n : ℂ) ^ (σ : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∑ n ∈ Finset.Icc 1 N, χ (n : ZMod m) / (n : ℂ))) := by
    have hterm_tend : ∀ n ∈ Finset.Icc 1 N,
        Tendsto (fun σ : ℝ => χ (n : ZMod m) / (n : ℂ) ^ (σ : ℂ))
          (𝓝[>] (1 : ℝ)) (𝓝 (χ (n : ZMod m) / (n : ℂ))) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn0R : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrpow : Tendsto (fun σ : ℝ => (n : ℝ) ^ σ) (𝓝[>] (1 : ℝ)) (𝓝 (n : ℝ)) := by
        simpa [Real.rpow_one] using
          ((Real.continuousAt_const_rpow (b := (1 : ℝ)) hn0R).tendsto).mono_left nhdsWithin_le_nhds
      have hden : Tendsto (fun σ : ℝ => (n : ℂ) ^ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (n : ℂ)) := by
        have hc : Tendsto (fun σ : ℝ => (((n : ℝ) ^ σ : ℝ) : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (n : ℂ)) :=
          (Complex.continuous_ofReal.tendsto (n : ℝ)).comp hrpow
        refine hc.congr fun σ => ?_
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
      exact tendsto_const_nhds.div hden hn0
    exact tendsto_finsetSum _ hterm_tend
  have hnorm_tend := (hcont_sum.sub hcont_L).norm
  exact le_of_tendsto hnorm_tend (eventually_nhdsWithin_of_forall fun σ hσ => hgt1 σ hσ)

/-! ## 5. Elementary bounds for the hyperbola induction -/

/-- Harmonic sum bound: `∑_{n=1}^N 1/n ≤ Real.log N + 1` for all `N ≥ 1`. -/
lemma harmonic_le_log_add_one {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < N + 1)) with hN0 | hN1
    · have h0 : N = 0 := by omega
      subst h0
      simp
    · have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hstep : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hN1pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hN1pos.ne' hNpos.ne']
        -- Use `1 - 1/t ≤ log t` with `t = (N + 1) / N`.
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hN1pos hNpos)
        have hid : 1 - (((N + 1 : ℕ) : ℝ) / (N : ℝ))⁻¹ = (1 : ℝ) / ((N + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih (by omega)]

/-- Power-sum bound: for `0 < δ ≤ 1` and `N ≥ 1`,
`∑_{b=1}^N b ^ (δ - 1) ≤ (N : ℝ) ^ δ / δ`. -/
lemma sum_rpow_sub_one_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ b ∈ Finset.Icc 1 N, (b : ℝ) ^ (δ - 1) ≤ (N : ℝ) ^ δ / δ := by
  -- Show each term satisfies `b ^ (δ - 1) ≤ (b ^ δ - (b - 1) ^ δ) / δ` via `1 - u^δ ≥ δ (1 - u)`?
  -- Wait: for concave `t ↦ t^δ` (`0 < δ ≤ 1`), `t^δ - s^δ ≥ δ * t^(δ-1) * (t - s)`!
  -- Proof of `δ * b^(δ-1) ≤ b^δ - (b-1)^δ` for `b ≥ 1`:
  -- Divide by `b^δ`: `δ / b ≤ 1 - (1 - 1/b)^δ`, i.e., `(1 - 1/b)^δ ≤ 1 - δ / b`,
  -- which is Bernoulli's inequality (`(1 + x)^δ ≤ 1 + δ x` for `x = -1/b ≥ -1`, `0 ≤ δ ≤ 1`)!
  have hterm : ∀ b : ℕ, 1 ≤ b →
      (b : ℝ) ^ (δ - 1) ≤ ((b : ℝ) ^ δ - ((b - 1 : ℕ) : ℝ) ^ δ) / δ := by
    intro b hb
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    rw [le_div_iff₀ hδ0]
    by_cases hb1 : b = 1
    · subst hb1
      simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow hδ0.ne', sub_zero]
      linarith
    · have hb_ge2 : 2 ≤ b := by omega
      have hbm1_pos : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
      -- Use concavity via `Real.rpow_le_one` or `Real.add_one_le_exp`?
      -- Even simpler: `(1 - 1/b)^δ = exp(δ * log(1 - 1/b)) ≤ exp(-δ/b)`? Wait: `exp(-x) ≥ 1 - x` goes the OTHER way!
      -- Use `1 - x ≤ (1 - x)^δ`? No, for `0 < δ ≤ 1` and `u ∈ (0, 1]`, `u^δ ≥ u`!
      -- WAIT: `u = 1 - 1/b`: `(1 - 1/b)^δ ≥ 1 - 1/b` gives `1 - (1-1/b)^δ ≤ 1/b`, NOT `≥ δ/b`!
      -- Instead use `Real.rpow_sub_rpow_ge` or MVT on `[b-1, b]`!
      -- By MVT on `g(t) = t^δ` on `[b - 1, b]`: `∃ c ∈ (b - 1, b), g(b) - g(b - 1) = δ * c^(δ - 1) * 1`.
      -- Since `δ - 1 ≤ 0` and `c < b`, `c^(δ - 1) ≥ b^(δ - 1)`, so `g(b) - g(b - 1) ≥ δ * b^(δ - 1)`!!
      have hlt : ((b - 1 : ℕ) : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : b - 1 < b)
      have hcont : ContinuousOn (fun t : ℝ => t ^ δ) (Set.Icc ((b - 1 : ℕ) : ℝ) (b : ℝ)) :=
        fun t ht => (Real.continuousAt_rpow_const t δ (Or.inl (lt_of_lt_of_le hbm1_pos ht.1).ne')).continuousWithinAt
      have hderiv : ∀ t ∈ Set.Ioo ((b - 1 : ℕ) : ℝ) (b : ℝ),
          HasDerivAt (fun s : ℝ => s ^ δ) (δ * t ^ (δ - 1)) t :=
        fun t ht => Real.hasDerivAt_rpow_const (Or.inl (hbm1_pos.trans ht.1).ne')
      obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ δ)
        (fun t => δ * t ^ (δ - 1)) hlt hcont hderiv
      have hsub1 : (b : ℝ) - ((b - 1 : ℕ) : ℝ) = 1 := by
        have : (b - 1) + 1 = b := by omega
        have hcast : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by exact_mod_cast this
        linarith
      rw [hsub1, div_one] at hceq
      have hcpos : 0 < c := hbm1_pos.trans hc.1
      have hpow_ge : (b : ℝ) ^ (δ - 1) ≤ c ^ (δ - 1) := by
        have hneg : 0 ≤ 1 - δ := by linarith
        rw [show δ - 1 = -(1 - δ) by ring, Real.rpow_neg hbpos.le, Real.rpow_neg hcpos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hcpos _)
          (Real.rpow_le_rpow hcpos.le hc.2.le hneg)
      rw [← hceq, mul_comm]
      exact mul_le_mul_of_nonneg_left hpow_ge hδ0.le
  calc
    ∑ b ∈ Finset.Icc 1 N, (b : ℝ) ^ (δ - 1)
        ≤ ∑ b ∈ Finset.Icc 1 N, ((b : ℝ) ^ δ - ((b - 1 : ℕ) : ℝ) ^ δ) / δ :=
          Finset.sum_le_sum fun b hb => hterm b (Finset.mem_Icc.mp hb).1
    _ = (∑ b ∈ Finset.Icc 1 N, ((b : ℝ) ^ δ - ((b - 1 : ℕ) : ℝ) ^ δ)) / δ :=
          (Finset.sum_div _ _ _).symm
    _ = (N : ℝ) ^ δ / δ := by
          congr 1
          have htele : ∀ k : ℕ, 1 ≤ k →
              ∑ b ∈ Finset.Icc 1 k, ((b : ℝ) ^ δ - ((b - 1 : ℕ) : ℝ) ^ δ) = (k : ℝ) ^ δ := by
            intro k
            induction k with
            | zero => intro h; omega
            | succ k ih =>
              intro hk
              rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 0 < k + 1)) with hk0 | hk1
              · have h0 : k = 0 := by omega
                subst h0
                simp [Real.zero_rpow hδ0.ne']
              · have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
                  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
                rw [hIcc, Finset.sum_insert hnot, Nat.add_sub_cancel, ih (by omega)]
                ring
          exact htele N hN

/-- Elementary polynomial dominates polylog: for every `k : ℕ`, there exists `C > 0` such that
`(Real.log x + 1) ^ k ≤ C * x ^ (1 / 4 : ℝ)` for all `x ≥ 1`. -/
lemma log_add_one_pow_le_rpow (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (Real.log x + 1) ^ k ≤ C * x ^ (1 / 4 : ℝ) := by
  -- Use `log x ≤ (1 / α) * x ^ α` for `α > 0`, with `α = 1 / (4 * (k + 1))`!
  let α : ℝ := 1 / (4 * ((k : ℝ) + 1))
  have hα_pos : 0 < α := by positivity
  refine ⟨((1 / α + 1) ^ k), by positivity, fun x hx => ?_⟩
  have hxpos : 0 < x := by linarith
  have hlog_le : Real.log x ≤ (1 / α) * x ^ α := by
    have h1 : α * Real.log x ≤ Real.exp (α * Real.log x) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hexp : Real.exp (α * Real.log x) = x ^ α := by
      rw [Real.rpow_def_of_pos hxpos, mul_comm]
    rw [hexp] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hα_pos, mul_comm]
    exact h1
  have h1_le : (1 : ℝ) ≤ x ^ α := Real.one_le_rpow hx hα_pos.le
  have hbase : Real.log x + 1 ≤ (1 / α + 1) * x ^ α := by
    nlinarith
  have hpow : (Real.log x + 1) ^ k ≤ ((1 / α + 1) * x ^ α) ^ k :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hx]) hbase k
  rw [mul_pow, ← Real.rpow_natCast (x ^ α) k, ← Real.rpow_mul hxpos.le] at hpow
  have hexp_le : α * (k : ℝ) ≤ 1 / 4 := by
    dsimp [α]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hrpow_le : x ^ (α * (k : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx hexp_le
  exact hpow.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))

/-- **Inductive Hyperbola Step:**
If `F(x) = c x + O(x^{1 - δ})` (`0 < δ ≤ 1/2`), `∑_{a ≤ x} ‖f a‖ ≤ M * x * (log x + 1)^k`,
and `χ ≠ 1` is a non-principal Dirichlet character mod `m`, then `dirichletConvC f χ` satisfies
`partialSumC (dirichletConvC f χ) x = (c * χ.LFunction 1) * x + O(x^{1 - δ / 2})` and
`∑_{n ≤ x} ‖dirichletConvC f χ n‖ ≤ M * x * (log x + 1)^(k + 1)`. -/
theorem hyperbola_conv_step {m : ℕ} [NeZero m] {f : ℕ → ℂ} {c : ℂ} {δ B M : ℝ} {k : ℕ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hF : ∀ x : ℝ, 1 ≤ x → ‖partialSumC f x - c * (x : ℂ)‖ ≤ B * x ^ (1 - δ))
    (habs : ∀ x : ℝ, 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n‖ ≤ M * x * (Real.log x + 1) ^ k)
    {χ : DirichletCharacter ℂ m} (hχ : χ ≠ 1) :
    ∃ B' : ℝ, 0 ≤ B' ∧
      (∀ x : ℝ, 1 ≤ x →
        ‖partialSumC (dirichletConvC f (fun n => χ n)) x - (c * χ.LFunction 1) * (x : ℂ)‖ ≤
          B' * x ^ (1 - δ / 2)) ∧
      (∀ x : ℝ, 1 ≤ x →
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖dirichletConvC f (fun n => χ n) n‖ ≤
          M * x * (Real.log x + 1) ^ (k + 1)) := by
  -- First prove the `L¹` norm growth bound (10 lines).
  have habs' : ∀ x : ℝ, 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖dirichletConvC f (fun n => χ n) n‖ ≤
        M * x * (Real.log x + 1) ^ (k + 1) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have hconv_le :
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖dirichletConvC f (fun n => χ n) n‖ ≤
          ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, ∑ a ∈ Finset.Icc 1 ⌊x / (b : ℝ)⌋₊, ‖f a‖ := by
      calc
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖dirichletConvC f (fun n => χ n) n‖
            ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, ‖f d‖ * (1 : ℝ) := by
              refine Finset.sum_le_sum fun n _ => (norm_sum_le _ _).trans ?_
              refine Finset.sum_le_sum fun d _ => ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (χ.norm_le_one _) (norm_nonneg _)
        _ = partialSum (dirichletConv (fun n => ‖f n‖) (fun _ => (1 : ℝ))) x := rfl
        _ = ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) * partialSum (fun n => ‖f n‖) (x / (b : ℝ)) :=
              partialSum_dirichletConv _ _ hx0
        _ = ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, ∑ a ∈ Finset.Icc 1 ⌊x / (b : ℝ)⌋₊, ‖f a‖ := by
              refine Finset.sum_congr rfl fun b _ => by simp [partialSum]
    refine hconv_le.trans ?_
    have hlogx_nn : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx]
    have hterm_le : ∀ b ∈ Finset.Icc 1 ⌊x⌋₊,
        ∑ a ∈ Finset.Icc 1 ⌊x / (b : ℝ)⌋₊, ‖f a‖ ≤
          M * x * (Real.log x + 1) ^ k * ((1 : ℝ) / (b : ℝ)) := by
      intro b hb
      simp only [Finset.mem_Icc] at hb
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.1
      have hbx : (b : ℝ) ≤ x := (Nat.cast_le.mpr hb.2).trans (Nat.floor_le hx0)
      have hxb_ge1 : 1 ≤ x / (b : ℝ) := (one_le_div (by positivity)).mpr hbx
      have hlog_le : Real.log (x / (b : ℝ)) + 1 ≤ Real.log x + 1 := by
        have := Real.log_le_log (by positivity) (div_le_self hx0 hb1)
        linarith
      calc
        ∑ a ∈ Finset.Icc 1 ⌊x / (b : ℝ)⌋₊, ‖f a‖
            ≤ M * (x / (b : ℝ)) * (Real.log (x / (b : ℝ)) + 1) ^ k := habs _ hxb_ge1
        _ ≤ M * (x / (b : ℝ)) * (Real.log x + 1) ^ k := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact pow_le_pow_left₀ (by linarith [Real.log_nonneg hxb_ge1]) hlog_le k
        _ = M * x * (Real.log x + 1) ^ k * ((1 : ℝ) / (b : ℝ)) := by ring
    have hfl_ge1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    calc
      ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, ∑ a ∈ Finset.Icc 1 ⌊x / (b : ℝ)⌋₊, ‖f a‖
          ≤ ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, M * x * (Real.log x + 1) ^ k * ((1 : ℝ) / (b : ℝ)) :=
            Finset.sum_le_sum hterm_le
      _ = M * x * (Real.log x + 1) ^ k * ∑ b ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) / (b : ℝ) := by
            rw [← Finset.mul_sum]
      _ ≤ M * x * (Real.log x + 1) ^ k * (Real.log (⌊x⌋₊ : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (harmonic_le_log_add_one hfl_ge1) (by positivity)
      _ ≤ M * x * (Real.log x + 1) ^ k * (Real.log x + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast hfl_ge1
            linarith [Real.log_le_log hfl_pos (Nat.floor_le hx0)]
      _ = M * x * (Real.log x + 1) ^ (k + 1) := by rw [pow_succ]; ring
  -- Second, prove the hyperbola asymptotic bound.
  obtain ⟨Clog, hClog_pos, hClog⟩ := log_add_one_pow_le_rpow k
  let B' : ℝ :=
    4 * ‖c‖ * (m : ℝ) + B / δ + (m : ℝ) * M * Clog + (‖c‖ + B) * (m : ℝ)
  have hB'_nn : 0 ≤ B' := by positivity
  refine ⟨B', hB'_nn, fun x hx => ?_, habs'⟩
  have hx0 : 0 ≤ x := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  set N := ⌊Real.sqrt x⌋₊
  have hN_ge1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hsqrt_ge1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
  have hN_le_sqrt : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg x)
  have hsqrt_le_2N : Real.sqrt x ≤ 2 * (N : ℝ) := by
    have hlt : Real.sqrt x < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    linarith
  have hsqrt_eq : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  -- Decompose using `partialSumC_dirichletConvC_hyperbola`.
  have hhyp := partialSumC_dirichletConvC_hyperbola f (fun n => χ n) hx
  dsimp only at hhyp
  have hdecomp :
      partialSumC (dirichletConvC f (fun n => χ n)) x - (c * χ.LFunction 1) * (x : ℂ) =
        (c * (x : ℂ) * ((∑ b ∈ Finset.Icc 1 N, χ (b : ZMod m) / (b : ℂ)) - χ.LFunction 1)) +
        (∑ b ∈ Finset.Icc 1 N,
          χ (b : ZMod m) * (partialSumC f (x / (b : ℝ)) - c * ((x / (b : ℝ) : ℝ) : ℂ))) +
        (∑ a ∈ Finset.Icc 1 N, f a * partialSumC (fun n => χ n) (x / (a : ℝ))) +
        (-(partialSumC f (N : ℝ) * partialSumC (fun n => χ n) (N : ℝ))) := by
    rw [hhyp]
    have hlin :
        ∑ b ∈ Finset.Icc 1 N,
            χ (b : ZMod m) * (partialSumC f (x / (b : ℝ)) - c * ((x / (b : ℝ) : ℝ) : ℂ)) =
          (∑ b ∈ Finset.Icc 1 N, χ (b : ZMod m) * partialSumC f (x / (b : ℝ))) -
            c * (x : ℂ) * (∑ b ∈ Finset.Icc 1 N, χ (b : ZMod m) / (b : ℂ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      ring
    rw [hlin]
    ring
  -- Bound Term 1: `‖c * x * (H_N(χ) - L(1, χ))‖ ≤ 4 * ‖c‖ * m * x ^ (1 - δ/2)`.
  have hT1 :
      ‖c * (x : ℂ) * ((∑ b ∈ Finset.Icc 1 N, χ (b : ZMod m) / (b : ℂ)) - χ.LFunction 1)‖ ≤
        (4 * ‖c‖ * (m : ℝ)) * x ^ (1 - δ / 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0]
    have hL := norm_harmonic_char_sub_LFunction_le hχ hN_ge1
    have h1 : ‖c‖ * x * ‖(∑ b ∈ Finset.Icc 1 N, χ (b : ZMod m) / (b : ℂ)) - χ.LFunction 1‖ ≤
        ‖c‖ * x * (2 * (m : ℝ) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have hxN : x / (N : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) := by
      rw [div_le_iff₀ hN_pos, ← hsqrt_eq]
      calc
        x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx0).symm
        _ ≤ Real.sqrt x * (2 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hsqrt_le_2N (Real.sqrt_nonneg x)
        _ = 2 * Real.sqrt x * (N : ℝ) := by ring
    have hrpow_le : x ^ (1 / 2 : ℝ) ≤ x ^ (1 - δ / 2) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    calc
      ‖c‖ * x * ‖(∑ b ∈ Finset.Icc 1 N, χ (b : ZMod m) / (b : ℂ)) - χ.LFunction 1‖
          ≤ ‖c‖ * x * (2 * (m : ℝ) / (N : ℝ)) := h1
      _ = 2 * ‖c‖ * (m : ℝ) * (x / (N : ℝ)) := by ring
      _ ≤ 2 * ‖c‖ * (m : ℝ) * (2 * x ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hxN (by positivity)
      _ = (4 * ‖c‖ * (m : ℝ)) * x ^ (1 / 2 : ℝ) := by ring
      _ ≤ (4 * ‖c‖ * (m : ℝ)) * x ^ (1 - δ / 2) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  -- Bound Term 2: `‖∑_{b=1}^N χ(b) (F(x/b) - c x/b)‖ ≤ (B / δ) * x ^ (1 - δ/2)`.
  have hT2 :
      ‖∑ b ∈ Finset.Icc 1 N,
          χ (b : ZMod m) * (partialSumC f (x / (b : ℝ)) - c * ((x / (b : ℝ) : ℝ) : ℂ))‖ ≤
        (B / δ) * x ^ (1 - δ / 2) := by
    have hsum_le :
        ‖∑ b ∈ Finset.Icc 1 N,
            χ (b : ZMod m) * (partialSumC f (x / (b : ℝ)) - c * ((x / (b : ℝ) : ℝ) : ℂ))‖ ≤
          ∑ b ∈ Finset.Icc 1 N, B * (x / (b : ℝ)) ^ (1 - δ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      simp only [Finset.mem_Icc] at hb
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      have hb_le_x : (b : ℝ) ≤ x := by
        have h1 : (b : ℝ) ≤ Real.sqrt x := (Nat.cast_le.mpr hb.2).trans hN_le_sqrt
        have h2 : Real.sqrt x ≤ x := Real.sqrt_le_iff.mpr ⟨hx0, by nlinarith⟩
        linarith
      have hxb_ge1 : 1 ≤ x / (b : ℝ) := (one_le_div hb_pos).mpr hb_le_x
      rw [norm_mul]
      calc
        ‖χ (b : ZMod m)‖ * ‖partialSumC f (x / (b : ℝ)) - c * ((x / (b : ℝ) : ℝ) : ℂ)‖
            ≤ 1 * (B * (x / (b : ℝ)) ^ (1 - δ)) :=
              mul_le_mul (χ.norm_le_one _) (hF _ hxb_ge1) (norm_nonneg _) zero_le_one
        _ = B * (x / (b : ℝ)) ^ (1 - δ) := one_mul _
    have hfac :
        ∑ b ∈ Finset.Icc 1 N, B * (x / (b : ℝ)) ^ (1 - δ) =
          B * x ^ (1 - δ) * ∑ b ∈ Finset.Icc 1 N, (b : ℝ) ^ (δ - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb_pos : (0 : ℝ) < (b : ℝ) := by
        have := (Finset.mem_Icc.mp hb).1; exact_mod_cast (by omega : 0 < b)
      rw [Real.div_rpow hx0 hb_pos.le, div_eq_mul_inv, ← Real.rpow_neg hb_pos.le,
          show -(1 - δ) = δ - 1 by ring]
      ring
    have hNpow : (N : ℝ) ^ δ ≤ x ^ (δ / 2) := by
      calc
        (N : ℝ) ^ δ ≤ (Real.sqrt x) ^ δ := Real.rpow_le_rpow hN_pos.le hN_le_sqrt hδ0.le
        _ = (x ^ (1 / 2 : ℝ)) ^ δ := by rw [hsqrt_eq]
        _ = x ^ (δ / 2) := by rw [← Real.rpow_mul hx0]; congr 1; ring
    have hxprod : x ^ (1 - δ) * x ^ (δ / 2) = x ^ (1 - δ / 2) := by
      rw [← Real.rpow_add (by linarith : 0 < x)]
      congr 1; ring
    calc
      ‖∑ b ∈ Finset.Icc 1 N,
          χ (b : ZMod m) * (partialSumC f (x / (b : ℝ)) - c * ((x / (b : ℝ) : ℝ) : ℂ))‖
          ≤ B * x ^ (1 - δ) * ∑ b ∈ Finset.Icc 1 N, (b : ℝ) ^ (δ - 1) := hfac ▸ hsum_le
      _ ≤ B * x ^ (1 - δ) * ((N : ℝ) ^ δ / δ) :=
            mul_le_mul_of_nonneg_left (sum_rpow_sub_one_le hδ0 (by linarith) hN_ge1) (by positivity)
      _ ≤ B * x ^ (1 - δ) * (x ^ (δ / 2) / δ) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNpow hδ0.le) (by positivity)
      _ = (B / δ) * (x ^ (1 - δ) * x ^ (δ / 2)) := by ring
      _ = (B / δ) * x ^ (1 - δ / 2) := by rw [hxprod]
  -- Bound Term 3: `‖∑_{a=1}^N f(a) G(x/a)‖ ≤ m * M * Clog * x ^ (1 - δ/2)`.
  have hT3 :
      ‖∑ a ∈ Finset.Icc 1 N, f a * partialSumC (fun n => χ n) (x / (a : ℝ))‖ ≤
        ((m : ℝ) * M * Clog) * x ^ (1 - δ / 2) := by
    have h1 :
        ‖∑ a ∈ Finset.Icc 1 N, f a * partialSumC (fun n => χ n) (x / (a : ℝ))‖ ≤
          (m : ℝ) * ∑ a ∈ Finset.Icc 1 N, ‖f a‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_mul, mul_comm (m : ℝ)]
      exact mul_le_mul_of_nonneg_left (norm_partialSumC_char_le hχ _) (norm_nonneg _)
    have hN_ge1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    have hsum_f : ∑ a ∈ Finset.Icc 1 N, ‖f a‖ ≤ M * (N : ℝ) * (Real.log (N : ℝ) + 1) ^ k := by
      simpa only [Nat.floor_natCast] using habs (N : ℝ) hN_ge1_real
    have hlog_le : (Real.log (N : ℝ) + 1) ^ k ≤ Clog * x ^ (1 / 4 : ℝ) := by
      have hN_le_x : (N : ℝ) ≤ x := hN_le_sqrt.trans (Real.sqrt_le_iff.mpr ⟨hx0, by nlinarith⟩)
      have hln : Real.log (N : ℝ) + 1 ≤ Real.log x + 1 := by
        linarith [Real.log_le_log hN_pos hN_le_x]
      exact (pow_le_pow_left₀ (by linarith [Real.log_nonneg hN_ge1_real]) hln k).trans (hClog x hx)
    have hpow34 : x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) ≤ x ^ (1 - δ / 2) := by
      rw [← Real.rpow_add (by linarith : 0 < x)]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    calc
      ‖∑ a ∈ Finset.Icc 1 N, f a * partialSumC (fun n => χ n) (x / (a : ℝ))‖
          ≤ (m : ℝ) * (M * (N : ℝ) * (Real.log (N : ℝ) + 1) ^ k) :=
            h1.trans (mul_le_mul_of_nonneg_left hsum_f (by positivity))
      _ ≤ (m : ℝ) * (M * x ^ (1 / 2 : ℝ) * (Clog * x ^ (1 / 4 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hsqrt_eq ▸ hN_le_sqrt) hM)
              hlog_le (pow_nonneg (by linarith [Real.log_nonneg hN_ge1_real]) k) (by positivity)
      _ = ((m : ℝ) * M * Clog) * (x ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
      _ ≤ ((m : ℝ) * M * Clog) * x ^ (1 - δ / 2) :=
            mul_le_mul_of_nonneg_left hpow34 (by positivity)
  -- Bound Term 4: `‖F(N) G(N)‖ ≤ (‖c‖ + B) * m * x ^ (1 - δ/2)`.
  have hT4 :
      ‖-(partialSumC f (N : ℝ) * partialSumC (fun n => χ n) (N : ℝ))‖ ≤
        ((‖c‖ + B) * (m : ℝ)) * x ^ (1 - δ / 2) := by
    rw [norm_neg, norm_mul]
    have hN_ge1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
    have hFN : ‖partialSumC f (N : ℝ)‖ ≤ (‖c‖ + B) * (N : ℝ) := by
      have h1 := norm_add_le (partialSumC f (N : ℝ) - c * ((N : ℝ) : ℂ)) (c * ((N : ℝ) : ℂ))
      rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hN_pos.le] at h1
      have h2 := hF (N : ℝ) hN_ge1_real
      have hpow_le : (N : ℝ) ^ (1 - δ) ≤ (N : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN_ge1_real (by linarith : 1 - δ ≤ 1)
      have h3 : B * (N : ℝ) ^ (1 - δ) ≤ B * (N : ℝ) := mul_le_mul_of_nonneg_left hpow_le hB
      linarith
    have hN_le_pow : (N : ℝ) ≤ x ^ (1 - δ / 2) := by
      calc
        (N : ℝ) ≤ x ^ (1 / 2 : ℝ) := hsqrt_eq ▸ hN_le_sqrt
        _ ≤ x ^ (1 - δ / 2) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    calc
      ‖partialSumC f (N : ℝ)‖ * ‖partialSumC (fun n => χ n) (N : ℝ)‖
          ≤ ((‖c‖ + B) * (N : ℝ)) * (m : ℝ) :=
            mul_le_mul hFN (norm_partialSumC_char_le hχ _) (norm_nonneg _) (by positivity)
      _ = ((‖c‖ + B) * (m : ℝ)) * (N : ℝ) := by ring
      _ ≤ ((‖c‖ + B) * (m : ℝ)) * x ^ (1 - δ / 2) :=
            mul_le_mul_of_nonneg_left hN_le_pow (by positivity)
  -- Combine all four bounds!
  rw [hdecomp]
  have h1234 :
      ‖(c * (x : ℂ) * ((∑ b ∈ Finset.Icc 1 N, χ (b : ZMod m) / (b : ℂ)) - χ.LFunction 1)) +
        (∑ b ∈ Finset.Icc 1 N,
          χ (b : ZMod m) * (partialSumC f (x / (b : ℝ)) - c * ((x / (b : ℝ) : ℝ) : ℂ))) +
        (∑ a ∈ Finset.Icc 1 N, f a * partialSumC (fun n => χ n) (x / (a : ℝ))) +
        (-(partialSumC f (N : ℝ) * partialSumC (fun n => χ n) (N : ℝ)))‖ ≤
      ‖c * (x : ℂ) * ((∑ b ∈ Finset.Icc 1 N, χ (b : ZMod m) / (b : ℂ)) - χ.LFunction 1)‖ +
      ‖∑ b ∈ Finset.Icc 1 N,
          χ (b : ZMod m) * (partialSumC f (x / (b : ℝ)) - c * ((x / (b : ℝ) : ℝ) : ℂ))‖ +
      ‖∑ a ∈ Finset.Icc 1 N, f a * partialSumC (fun n => χ n) (x / (a : ℝ))‖ +
      ‖-(partialSumC f (N : ℝ) * partialSumC (fun n => χ n) (N : ℝ))‖ := by
    have ha := norm_add_le
      ((c * (x : ℂ) * ((∑ b ∈ Finset.Icc 1 N, χ (b : ZMod m) / (b : ℂ)) - χ.LFunction 1)) +
        (∑ b ∈ Finset.Icc 1 N,
          χ (b : ZMod m) * (partialSumC f (x / (b : ℝ)) - c * ((x / (b : ℝ) : ℝ) : ℂ))) +
        (∑ a ∈ Finset.Icc 1 N, f a * partialSumC (fun n => χ n) (x / (a : ℝ))))
      (-(partialSumC f (N : ℝ) * partialSumC (fun n => χ n) (N : ℝ)))
    have hb := norm_add_le
      ((c * (x : ℂ) * ((∑ b ∈ Finset.Icc 1 N, χ (b : ZMod m) / (b : ℂ)) - χ.LFunction 1)) +
        (∑ b ∈ Finset.Icc 1 N,
          χ (b : ZMod m) * (partialSumC f (x / (b : ℝ)) - c * ((x / (b : ℝ) : ℝ) : ℂ))))
      (∑ a ∈ Finset.Icc 1 N, f a * partialSumC (fun n => χ n) (x / (a : ℝ)))
    have hc := norm_add_le
      (c * (x : ℂ) * ((∑ b ∈ Finset.Icc 1 N, χ (b : ZMod m) / (b : ℂ)) - χ.LFunction 1))
      (∑ b ∈ Finset.Icc 1 N,
        χ (b : ZMod m) * (partialSumC f (x / (b : ℝ)) - c * ((x / (b : ℝ) : ℝ) : ℂ)))
    linarith
  have hsum_B :
      (4 * ‖c‖ * (m : ℝ)) * x ^ (1 - δ / 2) + (B / δ) * x ^ (1 - δ / 2) +
        ((m : ℝ) * M * Clog) * x ^ (1 - δ / 2) + ((‖c‖ + B) * (m : ℝ)) * x ^ (1 - δ / 2) =
      B' * x ^ (1 - δ / 2) := by
    dsimp [B']; ring
  linarith

/-- Base case: the principal Dirichlet character `1 : DirichletCharacter ℂ m` satisfies
`‖partialSumC χ₀ x - (φ(m) / m) * x‖ ≤ (m + 1) * x ^ (1 / 2)` for all `x ≥ 1`. -/
lemma principal_char_asymptotic (m : ℕ) [NeZero m] :
    (∀ x : ℝ, 1 ≤ x →
      ‖partialSumC (fun n => (1 : DirichletCharacter ℂ m) n) x -
          ((m.totient : ℂ) / (m : ℂ)) * (x : ℂ)‖ ≤
        ((m : ℝ) + 1) * x ^ (1 - (1 / 2 : ℝ))) ∧
    (∀ x : ℝ, 1 ≤ x →
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(1 : DirichletCharacter ℂ m) n‖ ≤
        1 * x * (Real.log x + 1) ^ 0) := by
  have hm_pos : 0 < m := NeZero.pos m
  constructor
  · intro x hx
    have hx0 : 0 ≤ x := by linarith
    set N := ⌊x⌋₊
    -- Each complete block of `m` integers has exactly `m.totient` units!
    have hblock : ∀ q : ℕ,
        ∑ j ∈ Finset.range m, (1 : DirichletCharacter ℂ m) ((q * m + j + 1 : ℕ) : ZMod m) =
          (m.totient : ℂ) := by
      intro q
      have hsum_zmod : ∑ a : ZMod m, (1 : DirichletCharacter ℂ m) a = (m.totient : ℂ) := by
        have hunit : ∀ a : ZMod m,
            (1 : DirichletCharacter ℂ m) a = if IsUnit a then (1 : ℂ) else 0 := by
          intro a
          by_cases hu : IsUnit a
          · simp only [hu, ↓reduceIte, MulChar.one_apply hu]
          · simp only [hu, ↓reduceIte, MulChar.map_nonunit _ hu]
        simp_rw [hunit]
        rw [Finset.sum_boole]
        have hcard : (Finset.univ.filter (fun a : ZMod m => IsUnit a)).card = m.totient := by
          rw [← ZMod.card_units_eq_totient m]
          refine Finset.card_bij (fun a ha => (Finset.mem_filter.mp ha).2.unit) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a₁ ha₁ a₂ ha₂ heq
            have := congrArg Units.val heq
            simpa using this
          · intro u _
            exact ⟨(u : ZMod m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩,
              Units.ext rfl⟩
        exact_mod_cast hcard
      rw [← hsum_zmod]
      refine Finset.sum_nbij (fun j => ((q * m + j + 1 : ℕ) : ZMod m)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ < m := Finset.mem_range.mp (Finset.mem_coe.mp hj₁)
        have h2 : j₂ < m := Finset.mem_range.mp (Finset.mem_coe.mp hj₂)
        dsimp only at heq
        have hcast : ((j₁ : ℕ) : ZMod m) = ((j₂ : ℕ) : ZMod m) := by
          push_cast at heq
          have hqm : ((q : ZMod m) * (m : ZMod m)) = 0 := by simp
          rw [hqm, zero_add, zero_add] at heq
          exact add_right_cancel heq
        have hmod := (ZMod.natCast_eq_natCast_iff' j₁ j₂ m).mp hcast
        rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      · intro a _
        let k : ℕ := (a - 1).val
        have hk : k < m := ZMod.val_lt (a - 1)
        refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), ?_⟩
        dsimp only
        push_cast
        have hqm : ((q : ZMod m) * (m : ZMod m)) = 0 := by simp
        rw [hqm, zero_add, show (k : ZMod m) = a - 1 from ZMod.natCast_zmod_val (a - 1),
            sub_add_cancel]
      · intro _ _; rfl
    have hred : ∀ q r : ℕ,
        ∑ n ∈ Finset.Icc 1 (q * m + r), (1 : DirichletCharacter ℂ m) (n : ZMod m) =
          (q : ℂ) * (m.totient : ℂ) +
            ∑ j ∈ Finset.range r, (1 : DirichletCharacter ℂ m) ((q * m + j + 1 : ℕ) : ZMod m) := by
      intro q
      induction q with
      | zero =>
        intro r
        simp only [zero_mul, zero_add, Nat.cast_zero]
        refine Finset.sum_nbij (fun n => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; dsimp only at heq; omega
        · intro j hj
          have hjlt : j < r := Finset.mem_range.mp (Finset.mem_coe.mp hj)
          refine ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), rfl⟩
        · intro n hn; simp only [Finset.mem_Icc] at hn
          have : n - 1 + 1 = n := by omega
          rw [this]
      | succ q ih =>
        intro r
        have hsplit : Finset.Icc 1 ((q + 1) * m + r) =
            Finset.Icc 1 (q * m + m) ∪ Finset.Icc (q * m + m + 1) ((q + 1) * m + r) := by
          ext n; simp only [Finset.mem_union, Finset.mem_Icc]
          have : (q + 1) * m = q * m + m := by ring
          omega
        have hdisj : Disjoint (Finset.Icc 1 (q * m + m))
            (Finset.Icc (q * m + m + 1) ((q + 1) * m + r)) := by
          rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hsplit, Finset.sum_union hdisj, ih m, hblock q]
        have htail_eq :
            ∑ n ∈ Finset.Icc (q * m + m + 1) ((q + 1) * m + r),
              (1 : DirichletCharacter ℂ m) (n : ZMod m) =
            ∑ j ∈ Finset.range r,
              (1 : DirichletCharacter ℂ m) (((q + 1) * m + j + 1 : ℕ) : ZMod m) := by
          refine Finset.sum_nbij (fun n => n - ((q + 1) * m + 1)) ?_ ?_ ?_ ?_
          · intro n hn; simp only [Finset.mem_Icc] at hn
            have : (q + 1) * m = q * m + m := by ring
            exact Finset.mem_range.mpr (by omega)
          · intro n₁ hn₁ n₂ hn₂ heq; simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
            have : (q + 1) * m = q * m + m := by ring
            dsimp only at heq; omega
          · intro j hj
            have hjlt : j < r := Finset.mem_range.mp (Finset.mem_coe.mp hj)
            have : (q + 1) * m = q * m + m := by ring
            refine ⟨(q + 1) * m + j + 1,
              Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
          · intro n hn; simp only [Finset.mem_Icc] at hn
            have : (q + 1) * m = q * m + m := by ring
            have he : (q + 1) * m + (n - ((q + 1) * m + 1)) + 1 = n := by omega
            rw [he]
        rw [htail_eq]
        push_cast
        ring
    unfold partialSumC
    have hdiv : N = (N / m) * m + (N % m) := by
      rw [mul_comm]; exact (Nat.div_add_mod N m).symm
    change ‖(∑ n ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ m) (n : ZMod m)) -
        ((m.totient : ℂ) / (m : ℂ)) * (x : ℂ)‖ ≤ _
    rw [hdiv, hred (N / m) (N % m)]
    have hrew :
        ((N / m : ℕ) : ℂ) * (m.totient : ℂ) +
          (∑ j ∈ Finset.range (N % m),
            (1 : DirichletCharacter ℂ m) (((N / m) * m + j + 1 : ℕ) : ZMod m)) -
          ((m.totient : ℂ) / (m : ℂ)) * (x : ℂ) =
        (∑ j ∈ Finset.range (N % m),
            (1 : DirichletCharacter ℂ m) (((N / m) * m + j + 1 : ℕ) : ZMod m)) -
          ((m.totient : ℂ) / (m : ℂ)) * (((x - ((N / m * m : ℕ) : ℝ) : ℝ) : ℂ)) := by
      have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      push_cast
      field_simp
      ring
    rw [hrew]
    have hrem1 :
        ‖∑ j ∈ Finset.range (N % m),
            (1 : DirichletCharacter ℂ m) (((N / m) * m + j + 1 : ℕ) : ZMod m)‖ ≤ (m : ℝ) := by
      calc
        ‖∑ j ∈ Finset.range (N % m),
            (1 : DirichletCharacter ℂ m) (((N / m) * m + j + 1 : ℕ) : ZMod m)‖
            ≤ ∑ j ∈ Finset.range (N % m),
                ‖(1 : DirichletCharacter ℂ m) (((N / m) * m + j + 1 : ℕ) : ZMod m)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (N % m), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ => (1 : DirichletCharacter ℂ m).norm_le_one _
        _ = ((N % m : ℕ) : ℝ) := by simp
        _ ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt N hm_pos).le
    have hrem2 :
        ‖((m.totient : ℂ) / (m : ℂ)) * (((x - ((N / m * m : ℕ) : ℝ) : ℝ) : ℂ))‖ ≤ (m : ℝ) + 1 := by
      rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs]
      have htot_le : (m.totient : ℝ) / (m : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hm_pos)]
        exact_mod_cast Nat.totient_le m
      have hx_diff_nn : 0 ≤ x - ((N / m * m : ℕ) : ℝ) := by
        have h1 : N / m * m ≤ N := by omega
        have h2 : ((N / m * m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
        linarith [Nat.floor_le hx0]
      have hx_diff_le : x - ((N / m * m : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by
        have h1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : (N : ℝ) - ((N / m * m : ℕ) : ℝ) = ((N % m : ℕ) : ℝ) := by
          have : (N / m * m : ℕ) + (N % m) = N := hdiv.symm
          have hcast : ((N / m * m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast this
          linarith
        have h3 : ((N % m : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt N hm_pos).le
        linarith
      rw [abs_of_nonneg hx_diff_nn]
      calc
        (m.totient : ℝ) / (m : ℝ) * (x - ((N / m * m : ℕ) : ℝ))
            ≤ 1 * ((m : ℝ) + 1) :=
              mul_le_mul htot_le hx_diff_le hx_diff_nn zero_le_one
        _ = (m : ℝ) + 1 := one_mul _
    -- Wait: `(m) + (m + 1) = 2m + 1`; tighten `hrem1` + `hrem2`: actually note `hrem1 ≤ m` and `hrem2 ≤ m + 1`,
    -- wait `‖A - B‖ ≤ max(A, B)` since BOTH `A ≥ 0` and `B ≥ 0`!
    -- Even better: BOTH terms are NONNEGATIVE REALS! `0 ≤ A ≤ m` and `0 ≤ B ≤ m + 1` ⇒ `|A - B| ≤ m + 1`!
    have hA_real :
        ∃ A : ℝ, 0 ≤ A ∧ A ≤ (m : ℝ) ∧
          (∑ j ∈ Finset.range (N % m),
            (1 : DirichletCharacter ℂ m) (((N / m) * m + j + 1 : ℕ) : ZMod m)) = (A : ℂ) := by
      refine ⟨∑ j ∈ Finset.range (N % m),
          if IsUnit (((N / m) * m + j + 1 : ℕ) : ZMod m) then (1 : ℝ) else 0,
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num, ?_, ?_⟩
      · calc
          (∑ j ∈ Finset.range (N % m),
              if IsUnit (((N / m) * m + j + 1 : ℕ) : ZMod m) then (1 : ℝ) else 0)
              ≤ ∑ _j ∈ Finset.range (N % m), (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
          _ = ((N % m : ℕ) : ℝ) := by simp
          _ ≤ (m : ℝ) := by exact_mod_cast (Nat.mod_lt N hm_pos).le
      · rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hu : IsUnit (((N / m) * m + j + 1 : ℕ) : ZMod m)
        · simp only [hu, ↓reduceIte, MulChar.one_apply hu, Complex.ofReal_one]
        · simp only [hu, ↓reduceIte, MulChar.map_nonunit _ hu, Complex.ofReal_zero]
    obtain ⟨A, hA0, hAm, hAeq⟩ := hA_real
    rw [hAeq]
    have hB_eq :
        ((m.totient : ℂ) / (m : ℂ)) * (((x - ((N / m * m : ℕ) : ℝ) : ℝ) : ℂ)) =
          ((((m.totient : ℝ) / (m : ℝ)) * (x - ((N / m * m : ℕ) : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hB_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hB_nn : 0 ≤ ((m.totient : ℝ) / (m : ℝ)) * (x - ((N / m * m : ℕ) : ℝ)) := by
      have h1 : N / m * m ≤ N := by omega
      have h2 : ((N / m * m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      have hdiff : 0 ≤ x - ((N / m * m : ℕ) : ℝ) := by linarith [Nat.floor_le hx0]
      positivity
    have hB_le : ((m.totient : ℝ) / (m : ℝ)) * (x - ((N / m * m : ℕ) : ℝ)) ≤ (m : ℝ) + 1 := by
      rw [hB_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB_nn] at hrem2
      exact hrem2
    have habs_le : |A - ((m.totient : ℝ) / (m : ℝ)) * (x - ((N / m * m : ℕ) : ℝ))| ≤ (m : ℝ) + 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h1_le_rpow : (1 : ℝ) ≤ x ^ (1 - (1 / 2 : ℝ)) :=
      Real.one_le_rpow hx (by norm_num)
    calc
      |A - ((m.totient : ℝ) / (m : ℝ)) * (x - ((N / m * m : ℕ) : ℝ))|
          ≤ (m : ℝ) + 1 := habs_le
      _ = ((m : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ ((m : ℝ) + 1) * x ^ (1 - (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_le_rpow (by positivity)
  · intro x hx
    simp only [pow_zero, mul_one, one_mul]
    calc
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(1 : DirichletCharacter ℂ m) n‖
          ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => (1 : DirichletCharacter ℂ m).norm_le_one _
      _ = (⌊x⌋₊ : ℝ) := by simp
      _ ≤ x := Nat.floor_le (by linarith)

/-- Associativity and permutation invariance of `listDirichletConvC`. -/
lemma dirichletConvC_assoc (f g h : ℕ → ℂ) (n : ℕ) :
    dirichletConvC (dirichletConvC f g) h n = dirichletConvC f (dirichletConvC g h) n := by
  unfold dirichletConvC
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  let S₁ := n.divisors.sigma fun d => d.divisors
  let S₂ := n.divisors.sigma fun a => (n / a).divisors
  have h1 : (∑ d ∈ n.divisors, ∑ a ∈ d.divisors, f a * g (d / a) * h (n / d)) =
      ∑ p ∈ S₁, f p.2 * g (p.1 / p.2) * h (n / p.1) := by rw [Finset.sum_sigma']
  have h2 : (∑ a ∈ n.divisors, ∑ b ∈ (n / a).divisors, f a * (g b * h (n / a / b))) =
      ∑ q ∈ S₂, f q.1 * (g q.2 * h (n / q.1 / q.2)) := by rw [Finset.sum_sigma']
  rw [h1, h2]
  refine Finset.sum_nbij (fun p : Σ _ : ℕ, ℕ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S₁, S₂, Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hd_n, hn0⟩, ha_d, _⟩ := hp
    have ha_n : p.2 ∣ n := ha_d.trans hd_n
    have hna0 : n / p.2 ≠ 0 := by
      have hn_pos := Nat.pos_of_ne_zero hn0
      exact (Nat.div_pos (Nat.le_of_dvd hn_pos ha_n) (Nat.pos_of_dvd_of_pos ha_n hn_pos)).ne'
    have hq_dvd : p.1 / p.2 ∣ n / p.2 := by
      rcases hd_n with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [hc, Nat.mul_div_right_comm ha_d]
    exact ⟨⟨ha_n, hn0⟩, hq_dvd, hna0⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S₁, Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := by simpa using congrArg Sigma.snd heq
    have h1 : p₁.1 = p₂.1 := by
      rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hq, h2]
    exact Sigma.ext h1 (by simp [h2])
  · intro q hq
    simp only [S₂, Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hq
    obtain ⟨⟨ha_n, hn0⟩, hb_na, _⟩ := hq
    have hn_pos := Nat.pos_of_ne_zero hn0
    have ha_pos : 0 < q.1 := Nat.pos_of_dvd_of_pos ha_n hn_pos
    have hab_n : q.1 * q.2 ∣ n := by
      rcases hb_na with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      calc
        n = q.1 * (n / q.1) := (Nat.mul_div_cancel' ha_n).symm
        _ = q.1 * (q.2 * c) := by rw [hc]
        _ = q.1 * q.2 * c := (mul_assoc _ _ _).symm
    refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
    · simp only [S₁, Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors]
      have hab0 : q.1 * q.2 ≠ 0 := by
        intro h0; rw [h0, zero_dvd_iff] at hab_n; exact hn0 hab_n
      exact ⟨⟨hab_n, hn0⟩, dvd_mul_right q.1 q.2, hab0⟩
    · exact Sigma.ext rfl (by simp [Nat.mul_div_cancel_left q.2 ha_pos])
  · intro p hp
    simp only [S₁, Finset.mem_sigma, Nat.mem_divisors] at hp
    have hdiv : n / p.2 / (p.1 / p.2) = n / p.1 := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_div_cancel' hp.2.1]
    rw [hdiv, mul_assoc]

lemma listDirichletConvC_perm {L₁ L₂ : List (ℕ → ℂ)} (h : L₁.Perm L₂) :
    ∀ n, 1 ≤ n → listDirichletConvC L₁ n = listDirichletConvC L₂ n := by
  induction h with
  | nil => intro _ _; rfl
  | cons f _ ih =>
    intro n hn
    simp only [listDirichletConvC]
    unfold dirichletConvC
    refine Finset.sum_congr rfl fun d hd => ?_
    have hmem := Nat.mem_divisors.mp hd
    have hq1 : 1 ≤ n / d :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hmem.1) (Nat.pos_of_dvd_of_pos hmem.1 (by omega))
    rw [ih (n / d) hq1]
  | swap f g L =>
    intro n _
    simp only [listDirichletConvC]
    rw [← dirichletConvC_assoc, show dirichletConvC g f = dirichletConvC f g from
      funext (dirichletConvC_comm g f), dirichletConvC_assoc]
  | trans _ _ ih1 ih2 =>
    intro n hn
    exact (ih1 n hn).trans (ih2 n hn)

/-- **Linear Asymptotic of `cycloNormCount m`:**
`HasLogPowerAsymptotic (partialSum (cycloNormCount m)) 0 κ_m` with `0 < κ_m`. -/
theorem hasLogPowerAsymptotic_cycloNormCount (m : ℕ) [NeZero m] :
    ∃ κ : ℝ, HasLogPowerAsymptotic (partialSum (cycloNormCount m)) 0 κ := by
  -- Split `allChars m` as `1 :: nonPrinc` (up to permutation).
  let nonPrinc : List (DirichletCharacter ℂ m) :=
    ((Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1).toList
  have hperm : (allChars m).Perm (1 :: nonPrinc) := by
    have h1 : (Finset.univ : Finset (DirichletCharacter ℂ m)) =
        insert 1 ((Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1) :=
      (Finset.insert_erase (Finset.mem_univ 1)).symm
    have hnot : (1 : DirichletCharacter ℂ m) ∉
        (Finset.univ : Finset (DirichletCharacter ℂ m)).erase 1 :=
      Finset.notMem_erase 1 _
    unfold allChars
    rw [h1]
    exact Finset.toList_insert hnot
  have hne1 : ∀ χ ∈ nonPrinc, χ ≠ 1 := fun χ hχ =>
    (Finset.mem_erase.mp (Finset.mem_toList.mp hχ)).1
  -- Induction on any list `L` of non-principal characters.
  have hind : ∀ L : List (DirichletCharacter ℂ m), (∀ χ ∈ L, χ ≠ 1) →
      ∃ (δ B M : ℝ) (k : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 ≤ B ∧ 0 ≤ M ∧
        (∀ x : ℝ, 1 ≤ x →
          ‖partialSumC (listDirichletConvC (((1 : DirichletCharacter ℂ m) :: L).map fun χ n => χ n)) x -
              (((m.totient : ℂ) / (m : ℂ)) * (L.map fun χ => χ.LFunction 1).prod) * (x : ℂ)‖ ≤
            B * x ^ (1 - δ)) ∧
        (∀ x : ℝ, 1 ≤ x →
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ‖listDirichletConvC (((1 : DirichletCharacter ℂ m) :: L).map fun χ n => χ n) n‖ ≤
              M * x * (Real.log x + 1) ^ k) := by
    intro L
    induction L with
    | nil =>
      intro _
      obtain ⟨h1, h2⟩ := principal_char_asymptotic m
      refine ⟨1 / 2, (m : ℝ) + 1, 1, 0, by norm_num, le_rfl, by positivity, zero_le_one, ?_, ?_⟩
      · intro x hx
        have hconv : ∀ n, 1 ≤ n →
            listDirichletConvC [fun n => (1 : DirichletCharacter ℂ m) n] n =
              (1 : DirichletCharacter ℂ m) n :=
          fun n hn => dirichletConvC_one_right _ hn
        have hps : partialSumC (listDirichletConvC [fun n => (1 : DirichletCharacter ℂ m) n]) x =
            partialSumC (fun n => (1 : DirichletCharacter ℂ m) n) x := by
          unfold partialSumC
          refine Finset.sum_congr rfl fun n hn => hconv n (Finset.mem_Icc.mp hn).1
        simpa [hps] using h1 x hx
      · intro x hx
        have hconv : ∀ n, 1 ≤ n →
            listDirichletConvC [fun n => (1 : DirichletCharacter ℂ m) n] n =
              (1 : DirichletCharacter ℂ m) n :=
          fun n hn => dirichletConvC_one_right _ hn
        simpa only [List.map_cons, List.map_nil] using
          (Finset.sum_congr rfl fun n hn => by rw [hconv n (Finset.mem_Icc.mp hn).1]).trans_le
            (h2 x hx)
    | cons χ Ls ih =>
      intro hL
      have hχ : χ ≠ 1 := hL χ (List.mem_cons_self ..)
      have hLs : ∀ ψ ∈ Ls, ψ ≠ 1 := fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ)
      obtain ⟨δ, B, M, k, hδ0, hδ1, hB, hM, hF, habs⟩ := ih hLs
      obtain ⟨B', hB', hF', habs'⟩ := hyperbola_conv_step hδ0 hδ1 hB hM hF habs hχ
      -- `listDirichletConvC (1 :: χ :: Ls) = dirichletConvC (listDirichletConvC (1 :: Ls)) χ` on `n ≥ 1`.
      have hperm_step : (((1 : DirichletCharacter ℂ m) :: χ :: Ls).map fun ψ (n : ℕ) => ψ (n : ZMod m)).Perm
          ((fun (n : ℕ) => χ (n : ZMod m)) :: (((1 : DirichletCharacter ℂ m) :: Ls).map fun ψ (n : ℕ) => ψ (n : ZMod m))) := by
        simp only [List.map_cons]
        exact List.Perm.swap _ _ _
      have heq_step : ∀ n, 1 ≤ n →
          listDirichletConvC (((1 : DirichletCharacter ℂ m) :: χ :: Ls).map fun ψ n => ψ n) n =
            dirichletConvC
              (listDirichletConvC (((1 : DirichletCharacter ℂ m) :: Ls).map fun ψ n => ψ n))
              (fun n => χ n) n := by
        intro n hn
        rw [listDirichletConvC_perm hperm_step n hn, listDirichletConvC, dirichletConvC_comm]
      refine ⟨δ / 2, B', M, k + 1, by linarith, by linarith, hB', hM, ?_, ?_⟩
      · intro x hx
        have hps :
            partialSumC (listDirichletConvC (((1 : DirichletCharacter ℂ m) :: χ :: Ls).map fun ψ n => ψ n)) x =
            partialSumC (dirichletConvC
              (listDirichletConvC (((1 : DirichletCharacter ℂ m) :: Ls).map fun ψ n => ψ n))
              (fun n => χ n)) x := by
          unfold partialSumC
          refine Finset.sum_congr rfl fun n hn => heq_step n (Finset.mem_Icc.mp hn).1
        rw [hps]
        have hprod :
            ((m.totient : ℂ) / (m : ℂ)) * ((χ :: Ls).map fun ψ => ψ.LFunction 1).prod =
              (((m.totient : ℂ) / (m : ℂ)) * (Ls.map fun ψ => ψ.LFunction 1).prod) *
                χ.LFunction 1 := by
          simp only [List.map_cons, List.prod_cons]; ring
        rw [hprod]
        exact hF' x hx
      · intro x hx
        have hsum_eq :
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              ‖listDirichletConvC (((1 : DirichletCharacter ℂ m) :: χ :: Ls).map fun ψ n => ψ n) n‖ =
            ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              ‖dirichletConvC
                (listDirichletConvC (((1 : DirichletCharacter ℂ m) :: Ls).map fun ψ n => ψ n))
                (fun n => χ n) n‖ :=
          Finset.sum_congr rfl fun n hn => by rw [heq_step n (Finset.mem_Icc.mp hn).1]
        rw [hsum_eq]
        exact habs' x hx
  obtain ⟨δ, B, _, _, hδ0, _, hB, _, hF, _⟩ := hind nonPrinc hne1
  let cC : ℂ := ((m.totient : ℂ) / (m : ℂ)) * (nonPrinc.map fun χ => χ.LFunction 1).prod
  -- Rewrite `partialSumC (cycloNormCountC m) x` using `hperm`.
  have hps_eq : ∀ x,
      partialSumC (cycloNormCountC m) x =
        partialSumC (listDirichletConvC (((1 : DirichletCharacter ℂ m) :: nonPrinc).map fun χ n => χ n)) x := by
    intro x
    unfold partialSumC cycloNormCountC
    refine Finset.sum_congr rfl fun n hn =>
      listDirichletConvC_perm (hperm.map _) n (Finset.mem_Icc.mp hn).1
  -- Show `(partialSum (cycloNormCount m) x : ℂ) / (x : ℂ) → cC`.
  have htendC : Tendsto (fun x : ℝ => ((partialSum (cycloNormCount m) x / x : ℝ) : ℂ))
      atTop (𝓝 cC) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow_tend : Tendsto (fun x : ℝ => B * x ^ (-δ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-δ)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hδ0
      simpa using h1.const_mul B
    obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp hpow_tend) ε hε
    refine ⟨max X₀ 1, fun x hx => ?_⟩
    have hx1 : 1 ≤ x := (le_max_right X₀ 1).trans hx
    have hx0 : 0 < x := by linarith
    have hB_lt : B * x ^ (-δ) < ε := by
      have := hX₀ x ((le_max_left X₀ 1).trans hx)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    rw [dist_eq_norm]
    have hdiv_eq :
        ((partialSum (cycloNormCount m) x / x : ℝ) : ℂ) - cC =
          (partialSumC (cycloNormCountC m) x - cC * (x : ℂ)) / (x : ℂ) := by
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
      rw [partialSumC_eq_ofReal (fun n => (cycloNormCountC_eq_ofReal_nonneg m n).1) x]
      push_cast
      field_simp
    rw [hdiv_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hx0.le, hps_eq x]
    have hnum := hF x hx1
    have hpow_div : x ^ (1 - δ) / x = x ^ (-δ) := by
      rw [show (1 - δ : ℝ) = 1 + (-δ) by ring, Real.rpow_add hx0, Real.rpow_one,
          mul_div_cancel_left₀ _ hx0.ne']
    calc
      ‖partialSumC (listDirichletConvC (((1 : DirichletCharacter ℂ m) :: nonPrinc).map fun χ n => χ n)) x -
          cC * (x : ℂ)‖ / x
          ≤ (B * x ^ (1 - δ)) / x := div_le_div_of_nonneg_right hnum hx0.le
      _ = B * (x ^ (1 - δ) / x) := by ring
      _ = B * x ^ (-δ) := by rw [hpow_div]
      _ < ε := hB_lt
  -- Extract real & imaginary parts: `cC.im = 0`, `0 ≤ cC.re`, and `cC ≠ 0` ⇒ `0 < cC.re`!
  have htend_re : Tendsto (fun x : ℝ => partialSum (cycloNormCount m) x / x) atTop (𝓝 cC.re) := by
    have h := (Complex.continuous_re.tendsto cC).comp htendC
    exact h.congr fun x => by simp
  have hcim : cC.im = 0 := by
    have h := (Complex.continuous_im.tendsto cC).comp htendC
    have h0 : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 cC.im) :=
      h.congr fun x => by simp
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  have hc_ne0 : cC ≠ 0 := by
    have hm_tot : (m.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hprod_ne : (nonPrinc.map fun χ => χ.LFunction 1).prod ≠ 0 := by
      have hne_list : ∀ L : List (DirichletCharacter ℂ m), (∀ χ ∈ L, χ ≠ 1) →
          (L.map fun χ => χ.LFunction 1).prod ≠ 0 := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons χ Ls ih =>
          intro hL
          simp only [List.map_cons, List.prod_cons]
          exact mul_ne_zero
            (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
              (.inl (hL χ (List.mem_cons_self ..))) (by simp))
            (ih fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ))
      exact hne_list nonPrinc hne1
    exact mul_ne_zero (div_ne_zero hm_tot hm_ne) hprod_ne
  have hcre_nn : 0 ≤ cC.re := by
    refine ge_of_tendsto htend_re (eventually_atTop.mpr ⟨1, fun x hx => ?_⟩)
    exact div_nonneg (partialSum_nonneg (cycloNormCount_nonneg m) x) (by linarith)
  have hcre_pos : 0 < cC.re := by
    refine lt_of_le_of_ne hcre_nn fun h0 => hc_ne0 ?_
    exact Complex.ext h0.symm hcim
  refine ⟨cC.re, hcre_pos, ?_⟩
  simpa only [pow_zero, mul_one] using htend_re

/-! ## 6. Main Unconditional Theorem: `HasLogPowerAsymptotic (D_sum G S)` -/

/-- **Unconditional Conductor Asymptotic for Every Finite Nontrivial Group `G` and Prime Set `S`:**
Proves `∃ c, HasLogPowerAsymptotic (D_sum G S) (tau G - 1) c` (including `0 < c`) with ZERO
unproved hypotheses! -/
theorem exists_hasLogPowerAsymptotic_D_sum
    (G : Type*) [Group G] [Fintype G] [Nontrivial G] (S : PrimeSet) :
    ∃ c : ℝ, HasLogPowerAsymptotic (D_sum G S) (tau G - 1) c := by
  have hcard_ne0 : ∀ H : Subgroup G, NeZero (Nat.card H) := fun H =>
    ⟨(Nat.card_pos (α := H)).ne'⟩
  let a : Subgroup G → ℕ → ℝ := fun H => cycloNormCount (Nat.card H)
  have hκ_ex : ∀ H : Subgroup G, ∃ κ : ℝ, HasLogPowerAsymptotic (partialSum (a H)) 0 κ :=
    fun H => @hasLogPowerAsymptotic_cycloNormCount (Nat.card H) (hcard_ne0 H)
  choose κ hκ using hκ_ex
  let d : Subgroup G → ℕ := fun H => (Nat.card H).totient
  refine ⟨((∏ H ∈ cyclicSubgroups G, κ H) / (Nat.factorial (tau G - 1) : ℝ)) *
      ∑' n : ℕ, if 1 ≤ n then conductorEulerTail S a n / (n : ℝ) else 0, ?_⟩
  exact hasLogPowerAsymptotic_D_sum_of_euler_poly S a κ d
    (fun H _ => @isMult_cycloNormCount (Nat.card H) (hcard_ne0 H))
    (fun H _ => @cycloNormCount_nonneg (Nat.card H) (hcard_ne0 H))
    (fun H _ => hκ H)
    (fun H _ q _ => @cycloNormCount_prime (Nat.card H) (hcard_ne0 H) q.val q.property)
    (fun H _ q hq => @cycloNormCount_euler_poly (Nat.card H) (hcard_ne0 H) q hq)

end ECPoints.Conductor

#print axioms ECPoints.Conductor.prod_one_sub_char_X
#print axioms ECPoints.Conductor.cycloNormCount_prime
#print axioms ECPoints.Conductor.cycloNormCount_euler_poly
#print axioms ECPoints.Conductor.norm_harmonic_char_sub_LFunction_le
#print axioms ECPoints.Conductor.hyperbola_conv_step
#print axioms ECPoints.Conductor.hasLogPowerAsymptotic_cycloNormCount
#print axioms ECPoints.Conductor.exists_hasLogPowerAsymptotic_D_sum
