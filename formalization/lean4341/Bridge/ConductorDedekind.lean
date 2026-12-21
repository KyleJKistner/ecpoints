import Bridge.ConductorEuler

/-!
# Local Inverse-Polynomial Euler Factors for `ConductorEuler`

Discharges the three per-prime Euler-tail hypotheses (`hlocal`, `htail`, `hEulerPos`) of
`ECPoints.Conductor.hasLogPowerAsymptotic_D_sum_of_local_euler` unconditionally whenever each
multiplicative factor `a H` (`H ∈ cyclicSubgroups G`) has an inverse-polynomial local Euler
factor at every prime `q`:
  `∑_{e ≥ 0} a H (q ^ e) T ^ e = ∏_{k ∈ ks} (1 - T ^ k)⁻¹`
with `∀ k ∈ ks, 1 ≤ k` and `ks.sum ≤ d H`.

Main results (zero `sorry`, standard axioms only):
- `dirichletConv_prime_pow`: Dirichlet convolution at `q^e` equals Cauchy convolution `cauchyConv`.
- `dirichletInv_prime_pow_eq_of_cauchyConv`: uniqueness of Cauchy inverse pins `dirichletInv f (q^e)`.
- `eulerPoly_eq_zero_of_gt`, `sum_abs_eulerPoly_le`, `eval_eulerPoly`: degree, `L¹`-norm, and
  evaluation formulas for `eulerPoly ks = ∏_{k ∈ ks} (1 - T^k)`.
- `hasLogPowerAsymptotic_D_sum_of_euler_poly`: directly yields
  `HasLogPowerAsymptotic (D_sum G S) (tau G - 1) c` from `IsMult`, nonnegativity, linear
  asymptotic, prime values, and local inverse-polynomial Euler factors alone.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology
open scoped Classical BigOperators

/-! ## 1. Cauchy convolution on `ℕ → ℝ` and restriction of Dirichlet convolution to prime powers -/

/-- Cauchy convolution of two formal power series `ℕ → ℝ`. -/
def cauchyConv (f g : ℕ → ℝ) (e : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (e + 1), f i * g (e - i)

/-- Identity element for Cauchy convolution (`1` at `0`, `0` elsewhere). -/
def cauchyOne (e : ℕ) : ℝ :=
  if e = 0 then 1 else 0

/-- Iterated Cauchy convolution of a list of sequences `ℕ → ℝ`. -/
def listCauchyConv : List (ℕ → ℝ) → ℕ → ℝ
  | [] => cauchyOne
  | f :: fs => cauchyConv f (listCauchyConv fs)

lemma cauchyConv_zero (f g : ℕ → ℝ) : cauchyConv f g 0 = f 0 * g 0 := by
  simp [cauchyConv]

lemma cauchyConv_comm (f g : ℕ → ℝ) (e : ℕ) : cauchyConv f g e = cauchyConv g f e := by
  unfold cauchyConv
  rw [← Finset.sum_range_reflect (fun i => g i * f (e - i)) (e + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : e + 1 - 1 - i = e - i := by omega
  have h2 : e - (e - i) = i := by omega
  rw [h1, h2, mul_comm]

lemma cauchyConv_one_left (f : ℕ → ℝ) (e : ℕ) : cauchyConv cauchyOne f e = f e := by
  unfold cauchyConv cauchyOne
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos e))

lemma cauchyConv_one_right (f : ℕ → ℝ) (e : ℕ) : cauchyConv f cauchyOne e = f e := by
  rw [cauchyConv_comm, cauchyConv_one_left]

lemma cauchyConv_assoc (f g h : ℕ → ℝ) (e : ℕ) :
    cauchyConv (cauchyConv f g) h e = cauchyConv f (cauchyConv g h) e := by
  unfold cauchyConv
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

lemma listCauchyConv_append (L₁ L₂ : List (ℕ → ℝ)) (e : ℕ) :
    listCauchyConv (L₁ ++ L₂) e = cauchyConv (listCauchyConv L₁) (listCauchyConv L₂) e := by
  induction L₁ generalizing e with
  | nil =>
    simp [listCauchyConv, cauchyConv_one_left]
  | cons f fs ih =>
    simp only [List.cons_append, listCauchyConv]
    have hfun : listCauchyConv (fs ++ L₂) = cauchyConv (listCauchyConv fs) (listCauchyConv L₂) :=
      funext ih
    rw [hfun, ← cauchyConv_assoc]

/-- Support bound for Cauchy convolution. -/
lemma cauchyConv_eq_zero_of_gt {f g : ℕ → ℝ} {d₁ d₂ : ℕ}
    (hf : ∀ e, d₁ < e → f e = 0) (hg : ∀ e, d₂ < e → g e = 0)
    {e : ℕ} (he : d₁ + d₂ < e) :
    cauchyConv f g e = 0 := by
  unfold cauchyConv
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hi1 : d₁ < i
  · rw [hf i hi1, zero_mul]
  · have hi2 : d₂ < e - i := by omega
    rw [hg (e - i) hi2, mul_zero]

/-- `L¹`-norm submultiplicativity for finitely supported Cauchy convolution. -/
lemma sum_abs_cauchyConv_le {f g : ℕ → ℝ} {d₁ d₂ : ℕ}
    (hf : ∀ e, d₁ < e → f e = 0) (hg : ∀ e, d₂ < e → g e = 0) :
    ∑ e ∈ Finset.range (d₁ + d₂ + 1), |cauchyConv f g e| ≤
      (∑ i ∈ Finset.range (d₁ + 1), |f i|) * (∑ j ∈ Finset.range (d₂ + 1), |g j|) := by
  calc
    ∑ e ∈ Finset.range (d₁ + d₂ + 1), |cauchyConv f g e|
        ≤ ∑ e ∈ Finset.range (d₁ + d₂ + 1), ∑ i ∈ Finset.range (e + 1), |f i| * |g (e - i)| := by
          refine Finset.sum_le_sum fun e _ => ?_
          simpa [cauchyConv, abs_mul] using
            Finset.abs_sum_le_sum_abs (fun i => f i * g (e - i)) (Finset.range (e + 1))
    _ = ∑ p ∈ (Finset.range (d₁ + d₂ + 1)).sigma (fun e => Finset.range (e + 1)),
          |f p.2| * |g (p.1 - p.2)| := by
          rw [Finset.sum_sigma']
    _ ≤ ∑ p ∈ (Finset.range (d₁ + 1)) ×ˢ (Finset.range (d₂ + 1)), |f p.1| * |g p.2| := by
          -- Every nonzero term `(e, i)` has `i ≤ d₁` and `e - i ≤ d₂`.
          let S := (Finset.range (d₁ + d₂ + 1)).sigma fun e => Finset.range (e + 1)
          let S_nz := S.filter fun p => p.2 ≤ d₁ ∧ p.1 - p.2 ≤ d₂
          have hfilter : ∑ p ∈ S, |f p.2| * |g (p.1 - p.2)| =
              ∑ p ∈ S_nz, |f p.2| * |g (p.1 - p.2)| := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
            simp only [S_nz, Finset.mem_filter, hp, true_and, not_and_or, not_le] at hnot
            rcases hnot with h1 | h2
            · simp [hf _ h1]
            · simp [hg _ h2]
          rw [hfilter]
          refine le_of_eq (Finset.sum_nbij
            (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_)
          · intro p hp
            simp only [S_nz, S, Finset.mem_filter, Finset.mem_sigma,
              Finset.mem_range, Finset.mem_product] at hp ⊢
            omega
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [S_nz, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma,
              Finset.mem_range] at hp₁ hp₂
            have h2 : p₁.2 = p₂.2 := congrArg Prod.fst heq
            have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
            exact Sigma.ext (by omega) (by simp [h2])
          · intro q hq
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hq
            refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
            · simp only [S_nz, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma,
                Finset.mem_range]
              omega
            · exact Prod.ext rfl (by dsimp; omega)
          · intro p _; rfl
    _ = (∑ i ∈ Finset.range (d₁ + 1), |f i|) * (∑ j ∈ Finset.range (d₂ + 1), |g j|) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']

/-- Evaluation of finitely supported Cauchy convolution is multiplicative. -/
lemma eval_cauchyConv {f g : ℕ → ℝ} {d₁ d₂ : ℕ}
    (hf : ∀ e, d₁ < e → f e = 0) (hg : ∀ e, d₂ < e → g e = 0) (t : ℝ) :
    ∑ e ∈ Finset.range (d₁ + d₂ + 1), cauchyConv f g e * t ^ e =
      (∑ i ∈ Finset.range (d₁ + 1), f i * t ^ i) *
      (∑ j ∈ Finset.range (d₂ + 1), g j * t ^ j) := by
  calc
    ∑ e ∈ Finset.range (d₁ + d₂ + 1), cauchyConv f g e * t ^ e
        = ∑ e ∈ Finset.range (d₁ + d₂ + 1), ∑ i ∈ Finset.range (e + 1),
            (f i * t ^ i) * (g (e - i) * t ^ (e - i)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          unfold cauchyConv
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : t ^ i * t ^ (e - i) = t ^ e := by
            rw [← pow_add, Nat.add_sub_of_le hi_le]
          calc
            f i * g (e - i) * t ^ e = f i * g (e - i) * (t ^ i * t ^ (e - i)) := by rw [hpow]
            _ = (f i * t ^ i) * (g (e - i) * t ^ (e - i)) := by ring
    _ = ∑ p ∈ (Finset.range (d₁ + d₂ + 1)).sigma (fun e => Finset.range (e + 1)),
          (f p.2 * t ^ p.2) * (g (p.1 - p.2) * t ^ (p.1 - p.2)) := by
          rw [Finset.sum_sigma']
    _ = ∑ p ∈ (Finset.range (d₁ + 1)) ×ˢ (Finset.range (d₂ + 1)),
          (f p.1 * t ^ p.1) * (g p.2 * t ^ p.2) := by
          let S := (Finset.range (d₁ + d₂ + 1)).sigma fun e => Finset.range (e + 1)
          let S_nz := S.filter fun p => p.2 ≤ d₁ ∧ p.1 - p.2 ≤ d₂
          have hfilter :
              ∑ p ∈ S, (f p.2 * t ^ p.2) * (g (p.1 - p.2) * t ^ (p.1 - p.2)) =
                ∑ p ∈ S_nz, (f p.2 * t ^ p.2) * (g (p.1 - p.2) * t ^ (p.1 - p.2)) := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
            simp only [S_nz, Finset.mem_filter, hp, true_and, not_and_or, not_le] at hnot
            rcases hnot with h1 | h2
            · simp [hf _ h1]
            · simp [hg _ h2]
          rw [hfilter]
          refine Finset.sum_nbij
            (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
          · intro p hp
            simp only [S_nz, S, Finset.mem_filter, Finset.mem_sigma,
              Finset.mem_range, Finset.mem_product] at hp ⊢
            omega
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [S_nz, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma,
              Finset.mem_range] at hp₁ hp₂
            have h2 : p₁.2 = p₂.2 := congrArg Prod.fst heq
            have h1 : p₁.1 - p₁.2 = p₂.1 - p₂.2 := congrArg Prod.snd heq
            exact Sigma.ext (by omega) (by simp [h2])
          · intro q hq
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hq
            refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
            · simp only [S_nz, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma,
                Finset.mem_range]
              omega
            · exact Prod.ext rfl (by dsimp; omega)
          · intro p _; rfl
    _ = (∑ i ∈ Finset.range (d₁ + 1), f i * t ^ i) *
        (∑ j ∈ Finset.range (d₂ + 1), g j * t ^ j) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']

/-- Dirichlet convolution restricted to prime powers `q ^ e` is Cauchy convolution. -/
theorem dirichletConv_prime_pow (f g : ℕ → ℝ) {q : ℕ} (hq : q.Prime) (e : ℕ) :
    dirichletConv f g (q ^ e) =
      cauchyConv (fun i => f (q ^ i)) (fun i => g (q ^ i)) e := by
  unfold dirichletConv cauchyConv
  rw [Nat.divisors_prime_pow hq, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Function.Embedding.coeFn_mk]
  rw [Nat.pow_div hi_le hq.pos]

lemma listDirichletConv_prime_pow : ∀ (L : List (ℕ → ℝ)) {q : ℕ}, q.Prime → ∀ (e : ℕ),
    listDirichletConv L (q ^ e) =
      listCauchyConv (L.map fun f i => f (q ^ i)) e
  | [], _, hq, e => by
    simp only [listDirichletConv, List.map_nil, listCauchyConv, cauchyOne]
    by_cases he : e = 0
    · simp [he]
    · simp [he, hq.ne_one]
  | [f], _, _, e => by
    simp only [listDirichletConv, List.map_cons, List.map_nil, listCauchyConv, cauchyConv_one_right]
  | f :: g :: rest, q, hq, e => by
    have ih := listDirichletConv_prime_pow (g :: rest) hq
    change dirichletConv (listDirichletConv (g :: rest)) f (q ^ e) =
      cauchyConv (fun i => f (q ^ i)) (listCauchyConv ((g :: rest).map fun h i => h (q ^ i))) e
    rw [dirichletConv_comm, dirichletConv_prime_pow _ _ hq]
    unfold cauchyConv
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [ih]

/-- Uniqueness of Cauchy inverse: if `cauchyConv f h = cauchyOne` and `f 0 = 1`,
then `h` agrees with any other right inverse `h'`. -/
lemma cauchy_inv_unique {f h h' : ℕ → ℝ}
    (hh : ∀ e, cauchyConv f h e = cauchyOne e)
    (hh' : ∀ e, cauchyConv f h' e = cauchyOne e) :
    ∀ e, h e = h' e := by
  intro e
  have h1 : cauchyConv h (cauchyConv f h') e = h e := by
    have : cauchyConv f h' = cauchyOne := funext hh'
    rw [this, cauchyConv_one_right]
  have h2 : cauchyConv (cauchyConv h f) h' e = h' e := by
    have : cauchyConv h f = cauchyOne := funext fun k => by rw [cauchyConv_comm, hh]
    rw [this, cauchyConv_one_left]
  rw [← h1, ← cauchyConv_assoc, h2]

/-- If `cauchyConv (fun i => f (q^i)) h = cauchyOne`, then `dirichletInv f (q^e) = h e`. -/
theorem dirichletInv_prime_pow_eq_of_cauchyConv {f : ℕ → ℝ} (hf1 : f 1 = 1)
    {q : ℕ} (hq : q.Prime) {h : ℕ → ℝ}
    (hh : ∀ e, cauchyConv (fun i => f (q ^ i)) h e = cauchyOne e) :
    ∀ e, dirichletInv f (q ^ e) = h e := by
  refine cauchy_inv_unique (f := fun i => f (q ^ i)) ?_ hh
  intro e
  rw [← dirichletConv_prime_pow f (dirichletInv f) hq e,
      dirichletConv_dirichletInv_right hf1]
  unfold dirichletOne cauchyOne
  by_cases he : e = 0
  · simp [he]
  · simp [he, hq.ne_one]

/-! ## 2. Local inverse-polynomial factors `eulerPoly ks = ∏_{k ∈ ks} (1 - T^k)` -/

/-- Elementary local Euler factor `1 - T^k` (`k ≥ 1`) as a sequence `ℕ → ℝ`. -/
def eulerFactor (k : ℕ) (e : ℕ) : ℝ :=
  if e = 0 then 1 else if e = k then -1 else 0

/-- Product of elementary local Euler factors `∏_{k ∈ ks} (1 - T^k)` via Cauchy convolution. -/
def eulerPoly (ks : List ℕ) : ℕ → ℝ :=
  listCauchyConv (ks.map eulerFactor)

lemma eulerFactor_eq_zero_of_gt {k e : ℕ} (he : k < e) : eulerFactor k e = 0 := by
  unfold eulerFactor
  have h0 : e ≠ 0 := by omega
  have hk : e ≠ k := by omega
  simp [h0, hk]

lemma sum_abs_eulerFactor {k : ℕ} (hk : 1 ≤ k) :
    ∑ e ∈ Finset.range (k + 1), |eulerFactor k e| = 2 := by
  have h0_mem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hk0 : k ≠ 0 := by omega
  have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h0_mem
    · rw [Finset.mem_singleton.mp hx]; exact hk_mem
  rw [← Finset.sum_subset hsub (fun e _ hnot => by
    have h0 : e ≠ 0 := fun h => hnot (by simp [h])
    have hk' : e ≠ k := fun h => hnot (by simp [h])
    simp [eulerFactor, h0, hk'])]
  rw [Finset.sum_pair hk0.symm]
  simp [eulerFactor, hk0]
  norm_num

lemma eval_eulerFactor {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    ∑ e ∈ Finset.range (k + 1), eulerFactor k e * t ^ e = 1 - t ^ k := by
  have h0_mem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hk_mem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
  have hk0 : k ≠ 0 := by omega
  have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h0_mem
    · rw [Finset.mem_singleton.mp hx]; exact hk_mem
  rw [← Finset.sum_subset hsub (fun e _ hnot => by
    have h0 : e ≠ 0 := fun h => hnot (by simp [h])
    have hk' : e ≠ k := fun h => hnot (by simp [h])
    simp [eulerFactor, h0, hk'])]
  rw [Finset.sum_pair hk0.symm]
  simp [eulerFactor, hk0]
  ring

lemma eulerPoly_append (ks₁ ks₂ : List ℕ) (e : ℕ) :
    eulerPoly (ks₁ ++ ks₂) e = cauchyConv (eulerPoly ks₁) (eulerPoly ks₂) e := by
  unfold eulerPoly
  rw [List.map_append, listCauchyConv_append]

/-- Degree bound: `eulerPoly ks e = 0` for all `e > ks.sum`. -/
theorem eulerPoly_eq_zero_of_gt (ks : List ℕ) :
    ∀ e, ks.sum < e → eulerPoly ks e = 0 := by
  induction ks with
  | nil =>
    intro e he
    simp only [List.sum_nil] at he
    simp [eulerPoly, listCauchyConv, cauchyOne, Nat.ne_of_gt he]
  | cons k ks ih =>
    intro e he
    simp only [List.sum_cons] at he
    exact cauchyConv_eq_zero_of_gt (d₁ := k) (d₂ := ks.sum)
      (fun _ h => eulerFactor_eq_zero_of_gt h) ih he

/-- `L¹`-norm bound: `∑_{e ≤ ks.sum} |eulerPoly ks e| ≤ 2 ^ ks.length`. -/
theorem sum_abs_eulerPoly_le (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k) :
    ∑ e ∈ Finset.range (ks.sum + 1), |eulerPoly ks e| ≤ (2 : ℝ) ^ ks.length := by
  induction ks with
  | nil =>
    simp [eulerPoly, listCauchyConv, cauchyOne]
  | cons k ks ih =>
    have hk : 1 ≤ k := hks k (List.mem_cons_self ..)
    have hks' : ∀ r ∈ ks, 1 ≤ r := fun r hr => hks r (List.mem_cons_of_mem _ hr)
    simp only [List.sum_cons, List.length_cons, pow_succ', eulerPoly, List.map_cons, listCauchyConv]
    calc
      ∑ e ∈ Finset.range (k + ks.sum + 1), |cauchyConv (eulerFactor k) (eulerPoly ks) e|
          ≤ (∑ i ∈ Finset.range (k + 1), |eulerFactor k i|) *
            (∑ j ∈ Finset.range (ks.sum + 1), |eulerPoly ks j|) :=
            sum_abs_cauchyConv_le (fun _ h => eulerFactor_eq_zero_of_gt h)
              (eulerPoly_eq_zero_of_gt ks)
      _ = 2 * ∑ j ∈ Finset.range (ks.sum + 1), |eulerPoly ks j| := by
            rw [sum_abs_eulerFactor hk]
      _ ≤ 2 * (2 : ℝ) ^ ks.length :=
            mul_le_mul_of_nonneg_left (ih hks') (by norm_num)

/-- Exact evaluation: `∑_{e ≤ ks.sum} eulerPoly ks e * t^e = ∏_{k ∈ ks} (1 - t^k)`. -/
theorem eval_eulerPoly (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k) (t : ℝ) :
    ∑ e ∈ Finset.range (ks.sum + 1), eulerPoly ks e * t ^ e =
      (ks.map fun k => 1 - t ^ k).prod := by
  induction ks with
  | nil =>
    simp [eulerPoly, listCauchyConv, cauchyOne]
  | cons k ks ih =>
    have hk : 1 ≤ k := hks k (List.mem_cons_self ..)
    have hks' : ∀ r ∈ ks, 1 ≤ r := fun r hr => hks r (List.mem_cons_of_mem _ hr)
    simp only [List.sum_cons, List.map_cons, List.prod_cons, eulerPoly, listCauchyConv]
    change ∑ e ∈ Finset.range (k + ks.sum + 1),
        cauchyConv (eulerFactor k) (eulerPoly ks) e * t ^ e =
      (1 - t ^ k) * (ks.map fun k => 1 - t ^ k).prod
    rw [eval_cauchyConv (d₁ := k) (d₂ := ks.sum)
      (fun _ h => eulerFactor_eq_zero_of_gt h) (eulerPoly_eq_zero_of_gt ks) t,
      eval_eulerFactor hk t, ih hks']

/-- Positivity of `eval_eulerPoly` for `0 ≤ t < 1`. -/
lemma eval_eulerPoly_pos (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    0 < ∑ e ∈ Finset.range (ks.sum + 1), eulerPoly ks e * t ^ e := by
  rw [eval_eulerPoly ks hks t]
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hk : 1 ≤ k := hks k (List.mem_cons_self ..)
    have hks' : ∀ r ∈ ks, 1 ≤ r := fun r hr => hks r (List.mem_cons_of_mem _ hr)
    simp only [List.map_cons, List.prod_cons]
    have htk : t ^ k < 1 := pow_lt_one₀ ht0 ht1 (by omega)
    exact mul_pos (sub_pos.mpr htk) (ih hks')

lemma length_le_sum_of_one_le (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k) :
    ks.length ≤ ks.sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hk : 1 ≤ k := hks k (List.mem_cons_self ..)
    have hks' : ∀ r ∈ ks, 1 ≤ r := fun r hr => hks r (List.mem_cons_of_mem _ hr)
    have := ih hks'
    simp only [List.length_cons, List.sum_cons]
    omega

/-- Convolution of lists of Cauchy-invertible functions has Cauchy inverse equal to the
concatenated `eulerPoly`. -/
lemma listCauchyConv_eulerPoly {ι : Type*} (L : List ι) (f : ι → ℕ → ℝ) (ks : ι → List ℕ)
    (hinv : ∀ i ∈ L, ∀ e, cauchyConv (f i) (eulerPoly (ks i)) e = cauchyOne e) :
    ∀ e, cauchyConv (listCauchyConv (L.map f)) (eulerPoly (L.flatMap ks)) e = cauchyOne e := by
  induction L with
  | nil =>
    intro e
    simp [listCauchyConv, eulerPoly, cauchyConv_one_left]
  | cons i is ih =>
    intro e
    simp only [List.map_cons, listCauchyConv, List.flatMap_cons]
    have hfun : eulerPoly (ks i ++ is.flatMap ks) =
        cauchyConv (eulerPoly (ks i)) (eulerPoly (is.flatMap ks)) :=
      funext (eulerPoly_append (ks i) (is.flatMap ks))
    rw [hfun]
    have hcomm : cauchyConv (listCauchyConv (is.map f)) (eulerPoly (ks i)) =
        cauchyConv (eulerPoly (ks i)) (listCauchyConv (is.map f)) :=
      funext fun k => cauchyConv_comm _ _ k
    calc
      cauchyConv (cauchyConv (f i) (listCauchyConv (is.map f)))
          (cauchyConv (eulerPoly (ks i)) (eulerPoly (is.flatMap ks))) e
          = cauchyConv (f i) (cauchyConv (listCauchyConv (is.map f))
              (cauchyConv (eulerPoly (ks i)) (eulerPoly (is.flatMap ks)))) e :=
            cauchyConv_assoc _ _ _ e
      _ = cauchyConv (f i) (cauchyConv (cauchyConv (listCauchyConv (is.map f)) (eulerPoly (ks i)))
              (eulerPoly (is.flatMap ks))) e := by
            congr 1; exact funext fun k => (cauchyConv_assoc _ _ _ k).symm
      _ = cauchyConv (f i) (cauchyConv (cauchyConv (eulerPoly (ks i)) (listCauchyConv (is.map f)))
              (eulerPoly (is.flatMap ks))) e := by
            rw [hcomm]
      _ = cauchyConv (f i) (cauchyConv (eulerPoly (ks i))
              (cauchyConv (listCauchyConv (is.map f)) (eulerPoly (is.flatMap ks)))) e := by
            congr 1; exact funext fun k => cauchyConv_assoc _ _ _ k
      _ = cauchyConv (cauchyConv (f i) (eulerPoly (ks i)))
              (cauchyConv (listCauchyConv (is.map f)) (eulerPoly (is.flatMap ks))) e :=
            (cauchyConv_assoc _ _ _ e).symm
      _ = cauchyConv cauchyOne
              (cauchyConv (listCauchyConv (is.map f)) (eulerPoly (is.flatMap ks))) e := by
            rw [show cauchyConv (f i) (eulerPoly (ks i)) = cauchyOne from
              funext (hinv i (List.mem_cons_self ..))]
      _ = cauchyConv (listCauchyConv (is.map f)) (eulerPoly (is.flatMap ks)) e :=
            cauchyConv_one_left _ e
      _ = cauchyOne e :=
            ih (fun j hj => hinv j (List.mem_cons_of_mem _ hj)) e

/-! ## 3. Main Theorem: `HasLogPowerAsymptotic (D_sum G S)` from Inverse-Polynomial Euler Factors -/

/-- `sqfreeMult w` restricted to powers of a prime `q` vanishes for `e ≥ 2`. -/
lemma sqfreeMult_prime_pow_eq_zero (w : Nat.Primes → ℝ) {q : ℕ} (hq : q.Prime)
    {e : ℕ} (he : 1 < e) :
    sqfreeMult w (q ^ e) = 0 := by
  have hnot : ¬ Squarefree (q ^ e) := by
    intro hsq
    have hdvd : q * q ∣ q ^ e := by
      have : q ^ 2 ∣ q ^ e := Nat.pow_dvd_pow q he
      simpa [sq] using this
    exact hq.not_isUnit (hsq q hdvd)
  simp [sqfreeMult, hnot]

lemma sqfreeMult_prime_pow_zero (w : Nat.Primes → ℝ) (q : ℕ) :
    sqfreeMult w (q ^ 0) = 1 := by
  simp [sqfreeMult_one]

/-- **Unconditional Local-Euler Discharge Theorem:**
Discharges `hlocal`, `htail`, and `hEulerPos` in `hasLogPowerAsymptotic_D_sum_of_local_euler`
from inverse-polynomial local Euler factors `eulerPoly ks` of bounded degree `d H`. -/
theorem hasLogPowerAsymptotic_D_sum_of_euler_poly
    {G : Type*} [Group G] [Fintype G] [Nontrivial G]
    (S : PrimeSet)
    (a : Subgroup G → ℕ → ℝ) (κ : Subgroup G → ℝ) (d : Subgroup G → ℕ)
    (ha_mult : ∀ H ∈ cyclicSubgroups G, IsMult (a H))
    (ha_nonneg : ∀ H ∈ cyclicSubgroups G, ∀ n, 0 ≤ a H n)
    (ha_asymp : ∀ H ∈ cyclicSubgroups G, HasLogPowerAsymptotic (partialSum (a H)) 0 (κ H))
    (ha_prime : ∀ H ∈ cyclicSubgroups G, ∀ q : Nat.Primes, q ∉ S →
      a H q.val = if Nat.card H ∣ q.val - 1 then (Nat.totient (Nat.card H) : ℝ) else 0)
    (ha_euler : ∀ H ∈ cyclicSubgroups G, ∀ q : ℕ, q.Prime →
      ∃ ks : List ℕ, (∀ k ∈ ks, 1 ≤ k) ∧ ks.sum ≤ d H ∧
        ∀ e : ℕ, cauchyConv (fun i => a H (q ^ i)) (eulerPoly ks) e = cauchyOne e) :
    HasLogPowerAsymptotic (D_sum G S) (tau G - 1)
      (((∏ H ∈ cyclicSubgroups G, κ H) / (Nat.factorial (tau G - 1) : ℝ)) *
        ∑' n : ℕ, if 1 ≤ n then conductorEulerTail S a n / (n : ℝ) else 0) := by
  let L := (cyclicSubgroups G).toList
  let D : ℕ := ∑ H ∈ cyclicSubgroups G, d H
  let C : ℝ := (1 + (Fintype.card G : ℝ)) * (2 : ℝ) ^ D
  have hC : 0 ≤ C := by positivity
  let S_bad : Finset ℕ := S.image (fun q => q.val)
  have hS_sub : ∀ q : Nat.Primes, q ∈ S → q.val ∈ S_bad :=
    fun q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩
  have hF_one : conductorMainConv a 1 = 1 := by
    have hF_mult : IsMult (conductorMainConv a) :=
      isMult_listDirichletConv (L.map a) fun f hf => by
        rcases List.mem_map.mp hf with ⟨H, hH, rfl⟩
        exact ha_mult H (Finset.mem_toList.mp hH)
    exact hF_mult.one
  -- For each prime `q`, collect the concatenated local Euler polynomial `ks_all q`.
  have hprime_poly : ∀ q : ℕ, q.Prime →
      ∃ ks : List ℕ, (∀ k ∈ ks, 1 ≤ k) ∧ ks.sum ≤ D ∧
        ∀ e : ℕ, dirichletInv (conductorMainConv a) (q ^ e) = eulerPoly ks e := by
    intro q hqp
    have hchoice : ∀ H : Subgroup G,
        ∃ ks : List ℕ, H ∈ cyclicSubgroups G →
          (∀ k ∈ ks, 1 ≤ k) ∧ ks.sum ≤ d H ∧
          ∀ e : ℕ, cauchyConv (fun i => a H (q ^ i)) (eulerPoly ks) e = cauchyOne e := by
      intro H
      by_cases hH : H ∈ cyclicSubgroups G
      · obtain ⟨ks, h1, h2, h3⟩ := ha_euler H hH q hqp
        exact ⟨ks, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨[], fun h => absurd h hH⟩
    choose ks_of hks_of using hchoice
    refine ⟨L.flatMap ks_of, ?_, ?_, ?_⟩
    · intro k hk
      rcases List.mem_flatMap.mp hk with ⟨H, hHL, hkH⟩
      exact (hks_of H (Finset.mem_toList.mp hHL)).1 k hkH
    · have hsum_flat : (L.flatMap ks_of).sum = (L.map fun H => (ks_of H).sum).sum := by
        induction L with
        | nil => simp
        | cons H Hs ih => simp [List.flatMap_cons, List.sum_append, ih]
      rw [hsum_flat]
      have hD_eq : D = (L.map d).sum := by
        simp [D, L]
      rw [hD_eq]
      have hle_list : ∀ M : List (Subgroup G),
          (∀ H ∈ M, (ks_of H).sum ≤ d H) →
          (M.map fun H => (ks_of H).sum).sum ≤ (M.map d).sum := by
        intro M hM
        induction M with
        | nil => simp
        | cons H Hs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hM H (List.mem_cons_self ..))
            (ih fun J hJ => hM J (List.mem_cons_of_mem _ hJ))
      exact hle_list L fun H hHL => (hks_of H (Finset.mem_toList.mp hHL)).2.1
    · refine dirichletInv_prime_pow_eq_of_cauchyConv hF_one hqp ?_
      intro e
      have hF_q : (fun i => conductorMainConv a (q ^ i)) =
          listCauchyConv (L.map fun H i => a H (q ^ i)) := by
        funext i
        change listDirichletConv (L.map a) (q ^ i) = _
        rw [listDirichletConv_prime_pow (L.map a) hqp i, List.map_map]
        rfl
      rw [hF_q]
      exact listCauchyConv_eulerPoly L (fun H i => a H (q ^ i)) ks_of
        (fun H hHL => (hks_of H (Finset.mem_toList.mp hHL)).2.2) e
  -- Now discharge `hlocal`, `htail`, and `hEulerPos` for every prime `q`.
  have hlocal : ∀ q : ℕ, q.Prime →
      Summable (fun e : ℕ => |conductorEulerTail S a (q ^ e)| / (q : ℝ) ^ e) := by
    intro q hqp
    obtain ⟨ks, _, _, hks_inv⟩ := hprime_poly q hqp
    refine summable_of_ne_finset_zero (s := Finset.range (ks.sum + 2)) fun e he => ?_
    have hgt : 1 + ks.sum < e := by
      have := Finset.mem_range.not.mp he
      omega
    have hzero : conductorEulerTail S a (q ^ e) = 0 := by
      change dirichletConv (sqfreeMult (fun r => (localWeight G S r : ℝ)))
        (dirichletInv (conductorMainConv a)) (q ^ e) = 0
      rw [dirichletConv_prime_pow _ _ hqp]
      have hconv : cauchyConv (fun i => sqfreeMult (fun r => (localWeight G S r : ℝ)) (q ^ i))
          (fun i => dirichletInv (conductorMainConv a) (q ^ i)) e =
          cauchyConv (fun i => sqfreeMult (fun r => (localWeight G S r : ℝ)) (q ^ i))
            (eulerPoly ks) e := by
        unfold cauchyConv
        refine Finset.sum_congr rfl fun i _ => by dsimp only; rw [hks_inv]
      rw [hconv]
      exact cauchyConv_eq_zero_of_gt (d₁ := 1) (d₂ := ks.sum)
        (fun i hi => sqfreeMult_prime_pow_eq_zero _ hqp hi)
        (eulerPoly_eq_zero_of_gt ks) hgt
    simp [hzero]
  have htail : ∀ q : ℕ, q.Prime → q ∉ S_bad →
      (∑' e : ℕ, |conductorEulerTail S a (q ^ (e + 2))| / (q : ℝ) ^ (e + 2)) ≤ C / (q : ℝ) ^ 2 := by
    intro q hqp _
    obtain ⟨ks, hks1, hks_sum, hks_inv⟩ := hprime_poly q hqp
    let w_seq : ℕ → ℝ := fun i => sqfreeMult (fun r => (localWeight G S r : ℝ)) (q ^ i)
    have hg_eq : ∀ e, conductorEulerTail S a (q ^ e) = cauchyConv w_seq (eulerPoly ks) e := by
      intro e
      change dirichletConv (sqfreeMult (fun r => (localWeight G S r : ℝ)))
        (dirichletInv (conductorMainConv a)) (q ^ e) = _
      rw [dirichletConv_prime_pow _ _ hqp]
      unfold cauchyConv
      refine Finset.sum_congr rfl fun i _ => by dsimp only; rw [hks_inv]
    have hg_zero : ∀ e, 1 + ks.sum < e → conductorEulerTail S a (q ^ e) = 0 := by
      intro e he
      rw [hg_eq]
      exact cauchyConv_eq_zero_of_gt (d₁ := 1) (d₂ := ks.sum)
        (fun i hi => sqfreeMult_prime_pow_eq_zero _ hqp hi)
        (eulerPoly_eq_zero_of_gt ks) he
    have htsum_eq :
        (∑' e : ℕ, |conductorEulerTail S a (q ^ (e + 2))| / (q : ℝ) ^ (e + 2)) =
          ∑ e ∈ Finset.range (ks.sum), |conductorEulerTail S a (q ^ (e + 2))| / (q : ℝ) ^ (e + 2) := by
      refine tsum_eq_sum fun e he => ?_
      have hge : ks.sum ≤ e := by
        have := Finset.mem_range.not.mp he
        omega
      rw [hg_zero (e + 2) (by omega)]
      simp
    rw [htsum_eq]
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqp.one_lt.le
    have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have hstep1 :
        ∑ e ∈ Finset.range (ks.sum), |conductorEulerTail S a (q ^ (e + 2))| / (q : ℝ) ^ (e + 2) ≤
          (∑ e ∈ Finset.range (ks.sum), |conductorEulerTail S a (q ^ (e + 2))|) / (q : ℝ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun e _ => ?_
      refine div_le_div_of_nonneg_left (abs_nonneg _) hq2_pos ?_
      exact pow_le_pow_right₀ hq_ge1 (by omega)
    have hstep2 :
        ∑ e ∈ Finset.range (ks.sum), |conductorEulerTail S a (q ^ (e + 2))| ≤
          ∑ e ∈ Finset.range (1 + ks.sum + 1), |cauchyConv w_seq (eulerPoly ks) e| := by
      calc
        ∑ e ∈ Finset.range (ks.sum), |conductorEulerTail S a (q ^ (e + 2))|
            = ∑ e ∈ Finset.range (ks.sum), |cauchyConv w_seq (eulerPoly ks) (e + 2)| := by
              refine Finset.sum_congr rfl fun e _ => by rw [hg_eq]
        _ = ∑ j ∈ (Finset.range (ks.sum)).image (· + 2), |cauchyConv w_seq (eulerPoly ks) j| := by
              rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
        _ ≤ ∑ e ∈ Finset.range (1 + ks.sum + 1), |cauchyConv w_seq (eulerPoly ks) e| := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
              intro j hj
              rcases Finset.mem_image.mp hj with ⟨e, he, rfl⟩
              exact Finset.mem_range.mpr (by have := Finset.mem_range.mp he; omega)
    have hw_sum : ∑ i ∈ Finset.range 2, |w_seq i| ≤ 1 + (Fintype.card G : ℝ) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hw0 : w_seq 0 = 1 := sqfreeMult_prime_pow_zero _ q
      have hw1 : w_seq 1 = (localWeight G S ⟨q, hqp⟩ : ℝ) := by
        change sqfreeMult (fun r => (localWeight G S r : ℝ)) (q ^ 1) = _
        rw [pow_one]
        exact sqfreeMult_prime _ ⟨q, hqp⟩
      rw [hw0, hw1, abs_of_nonneg zero_le_one, abs_of_nonneg (Nat.cast_nonneg _)]
      have hcard_le : localWeight G S ⟨q, hqp⟩ ≤ Fintype.card G := by
        unfold localWeight
        split_ifs
        · exact Nat.zero_le _
        · calc
            ∑ H ∈ cyclicSubgroups G,
                (if Nat.card H ∣ q - 1 then Nat.totient (Nat.card H) else 0)
                ≤ ∑ H ∈ cyclicSubgroups G, Nat.totient (Nat.card H) := by
                  refine Finset.sum_le_sum fun H _ => by split_ifs <;> omega
            _ = Fintype.card G - 1 := sum_totient_cyclicSubgroups G
            _ ≤ Fintype.card G := Nat.sub_le _ _
      have hcard_le' : (localWeight G S ⟨q, hqp⟩ : ℝ) ≤ (Fintype.card G : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    have hstep3 :
        ∑ e ∈ Finset.range (1 + ks.sum + 1), |cauchyConv w_seq (eulerPoly ks) e| ≤ C := by
      have hle_conv := sum_abs_cauchyConv_le (d₁ := 1) (d₂ := ks.sum)
        (f := w_seq) (g := eulerPoly ks)
        (fun i hi => sqfreeMult_prime_pow_eq_zero _ hqp hi)
        (eulerPoly_eq_zero_of_gt ks)
      have hlen_le : ks.length ≤ D := (length_le_sum_of_one_le ks hks1).trans hks_sum
      have h2pow : (2 : ℝ) ^ ks.length ≤ (2 : ℝ) ^ D :=
        pow_le_pow_right₀ (by norm_num) hlen_le
      have hpoly_le : ∑ j ∈ Finset.range (ks.sum + 1), |eulerPoly ks j| ≤ (2 : ℝ) ^ D :=
        (sum_abs_eulerPoly_le ks hks1).trans h2pow
      have hpoly_nn : 0 ≤ ∑ j ∈ Finset.range (ks.sum + 1), |eulerPoly ks j| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      exact hle_conv.trans (mul_le_mul hw_sum hpoly_le hpoly_nn (by positivity))
    exact hstep1.trans (div_le_div_of_nonneg_right (hstep2.trans hstep3) hq2_pos.le)
  have hEulerPos : ∀ q : ℕ, q.Prime →
      0 < ∑' e : ℕ, conductorEulerTail S a (q ^ e) / (q : ℝ) ^ e := by
    intro q hqp
    obtain ⟨ks, hks1, _, hks_inv⟩ := hprime_poly q hqp
    let w_seq : ℕ → ℝ := fun i => sqfreeMult (fun r => (localWeight G S r : ℝ)) (q ^ i)
    have hg_eq : ∀ e, conductorEulerTail S a (q ^ e) = cauchyConv w_seq (eulerPoly ks) e := by
      intro e
      change dirichletConv (sqfreeMult (fun r => (localWeight G S r : ℝ)))
        (dirichletInv (conductorMainConv a)) (q ^ e) = _
      rw [dirichletConv_prime_pow _ _ hqp]
      unfold cauchyConv
      refine Finset.sum_congr rfl fun i _ => by dsimp only; rw [hks_inv]
    have htsum_eq :
        (∑' e : ℕ, conductorEulerTail S a (q ^ e) / (q : ℝ) ^ e) =
          ∑ e ∈ Finset.range (1 + ks.sum + 1),
            cauchyConv w_seq (eulerPoly ks) e * ((1 : ℝ) / (q : ℝ)) ^ e := by
      rw [tsum_eq_sum (s := Finset.range (1 + ks.sum + 1))]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [hg_eq, one_div, inv_pow, div_eq_mul_inv]
      · intro e he
        have hgt : 1 + ks.sum < e := by
          have := Finset.mem_range.not.mp he
          omega
        rw [hg_eq, cauchyConv_eq_zero_of_gt (d₁ := 1) (d₂ := ks.sum)
          (fun i hi => sqfreeMult_prime_pow_eq_zero _ hqp hi)
          (eulerPoly_eq_zero_of_gt ks) hgt, zero_div]
    rw [htsum_eq, eval_cauchyConv (d₁ := 1) (d₂ := ks.sum)
      (fun i hi => sqfreeMult_prime_pow_eq_zero _ hqp hi)
      (eulerPoly_eq_zero_of_gt ks) ((1 : ℝ) / (q : ℝ))]
    have hw_pos : 0 < ∑ i ∈ Finset.range 2, w_seq i * ((1 : ℝ) / (q : ℝ)) ^ i := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hw0 : w_seq 0 = 1 := sqfreeMult_prime_pow_zero _ q
      have hw1 : w_seq 1 = (localWeight G S ⟨q, hqp⟩ : ℝ) := by
        change sqfreeMult (fun r => (localWeight G S r : ℝ)) (q ^ 1) = _
        rw [pow_one]
        exact sqfreeMult_prime _ ⟨q, hqp⟩
      rw [hw0, hw1]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
      have hterm_nn : 0 ≤ (localWeight G S ⟨q, hqp⟩ : ℝ) * ((1 : ℝ) / (q : ℝ)) ^ 1 := by
        positivity
      simp only [pow_zero, mul_one]
      linarith
    have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.one_lt
    have ht0 : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ) := by positivity
    have ht1 : (1 : ℝ) / (q : ℝ) < 1 := (div_lt_one (by positivity)).mpr hq_gt1
    exact mul_pos hw_pos (eval_eulerPoly_pos ks hks1 ht0 ht1)
  exact hasLogPowerAsymptotic_D_sum_of_local_euler S S_bad C hC hS_sub a κ
    ha_mult ha_nonneg ha_asymp ha_prime hlocal htail hEulerPos

end ECPoints.Conductor

#print axioms ECPoints.Conductor.dirichletConv_prime_pow
#print axioms ECPoints.Conductor.dirichletInv_prime_pow_eq_of_cauchyConv
#print axioms ECPoints.Conductor.eulerPoly_eq_zero_of_gt
#print axioms ECPoints.Conductor.sum_abs_eulerPoly_le
#print axioms ECPoints.Conductor.eval_eulerPoly
#print axioms ECPoints.Conductor.hasLogPowerAsymptotic_D_sum_of_euler_poly
