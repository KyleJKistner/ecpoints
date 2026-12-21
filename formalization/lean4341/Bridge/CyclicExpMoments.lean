import Bridge.JointHaarReduction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Exponential moment convergence for cyclic `C_p` extensions (`cor:points`)

Formalizes the uniform-integrability / Cauchy–Schwarz step of `stablepoints.tex` (`cor:points`,
#L29-L33), proving `Statement.TheoremCyclicExpMoments E p` from:
1. Rank and `p^∞`-Selmer corank stability with probability `→ 1` (already implied by
   `Statement.TheoremSimultaneousStability E p (Multiplicative (ZMod p.val))`), and
2. A uniform exponential-moment bound `E[exp(v * B φ)] ≤ M` for all `v > 0` on a dominating
   upper bound `B` for the rank/corank jump (in the paper, `B(φ) = (p - 1) d_χ`).

Main results (zero `sorry`, standard axioms only):
- `uniformExpect_sub_one_le_sqrt_sq_mul_sqrt_prob_not`: finite Cauchy–Schwarz bound
  `0 ≤ E[f] - 1 ≤ √E[f^2] · √(1 - P(A))` when `f ≥ 1` and `f = 1` on `A`.
- `uniformExpect_exp_tendsto_one_of_prob_one_and_bound`: convergence in probability to `0` +
  uniform `L^2` exponential moment bound `E[exp(2u Δ)] ≤ M` implies `E[exp(u Δ)] → 1`.
- `theoremCyclicExpMoments_of_stability_and_exp_bound`: general reduction of locked
  `Statement.TheoremCyclicExpMoments E p`.
- `theoremCyclicExpMoments_of_stability_and_cor10`: sharp reduction under `SAV.Corollary1_10`
  (discharging monotonicity of `.toNat` ranks and identifying rank and corank jumps).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology
open scoped Classical
open ECPoints.Statement ECPoints.Curve ECPoints.Stability

/-! ## 1. Finite Cauchy–Schwarz and uniform integrability on `uniformExpect` -/

lemma uniformExpect_eq_finset_sum {α : Type*} {S : Set α} (hS : S.Finite) (f : α → ℝ) :
    uniformExpect S f = (∑ x ∈ hS.toFinset, f x) / (hS.toFinset.card : ℝ) := by
  unfold uniformExpect
  have hcard : Nat.card S = hS.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hS]
  rw [hcard]
  congr 1
  have : Fintype S := hS.fintype
  rw [tsum_fintype]
  refine Finset.sum_bij (fun (x : S) _ => x.1) ?_ ?_ ?_ ?_
  · intro x _
    exact hS.mem_toFinset.mpr x.2
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro y hy
    exact ⟨⟨y, hS.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩
  · intro _ _
    rfl

lemma uniformProb_eq_finset_card_div {α : Type*} {S : Set α} (hS : S.Finite) (P : α → Prop) :
    uniformProb S P = ((hS.toFinset.filter P).card : ℝ) / (hS.toFinset.card : ℝ) := by
  unfold uniformProb
  have hcardS : Nat.card S = hS.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card S hS]
  have hcardP : Nat.card {x : S | P x.1} = (hS.toFinset.filter P).card := by
    have : Fintype S := hS.fintype
    rw [Nat.card_eq_fintype_card]
    symm
    refine Finset.card_bij (fun (a : α) (ha : a ∈ hS.toFinset.filter P) =>
        (⟨⟨a, hS.mem_toFinset.mp (Finset.mem_filter.mp ha).1⟩,
          (Finset.mem_filter.mp ha).2⟩ : {x : S | P x.1})) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h
      exact congrArg (fun z : {x : S | P x.1} => z.1.1) h
    · intro z _
      refine ⟨z.1.1, Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr z.1.2, z.2⟩, ?_⟩
      ext
      rfl
  rw [hcardS, hcardP]

lemma one_sub_uniformProb_eq_not {α : Type*} {S : Set α} (hS : S.Finite) (hNE : S.Nonempty)
    (P : α → Prop) :
    1 - uniformProb S P =
      ((hS.toFinset.filter fun x => ¬ P x).card : ℝ) / (hS.toFinset.card : ℝ) := by
  rw [uniformProb_eq_finset_card_div hS P]
  have hpos : (0 : ℝ) < (hS.toFinset.card : ℝ) := by
    obtain ⟨x, hx⟩ := hNE
    exact_mod_cast Finset.card_pos.mpr ⟨x, hS.mem_toFinset.mpr hx⟩
  have hadd : (hS.toFinset.filter P).card + (hS.toFinset.filter fun x => ¬ P x).card =
      hS.toFinset.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq]
  have haddR :
      ((hS.toFinset.filter P).card : ℝ) + ((hS.toFinset.filter fun x => ¬ P x).card : ℝ) =
        (hS.toFinset.card : ℝ) := by
    exact_mod_cast hadd
  rw [one_sub_div hpos.ne']
  congr 1
  linarith

/-- Lower bound: if `1 ≤ f x` on a finite nonempty set `S`, then `1 ≤ uniformExpect S f`. -/
theorem one_le_uniformExpect {α : Type*} {S : Set α} (hS : S.Finite) (hNE : S.Nonempty)
    {f : α → ℝ} (hf : ∀ x ∈ S, 1 ≤ f x) :
    1 ≤ uniformExpect S f := by
  rw [uniformExpect_eq_finset_sum hS f]
  have hpos : (0 : ℝ) < (hS.toFinset.card : ℝ) := by
    obtain ⟨x, hx⟩ := hNE
    exact_mod_cast Finset.card_pos.mpr ⟨x, hS.mem_toFinset.mpr hx⟩
  rw [one_le_div hpos]
  calc
    (hS.toFinset.card : ℝ) = ∑ _x ∈ hS.toFinset, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ hS.toFinset, f x :=
      Finset.sum_le_sum fun x hx => hf x (hS.mem_toFinset.mp hx)

/-- Monotonicity of `uniformExpect` on finite sets. -/
theorem uniformExpect_mono {α : Type*} {S : Set α} (hS : S.Finite)
    {f g : α → ℝ} (hfg : ∀ x ∈ S, f x ≤ g x) :
    uniformExpect S f ≤ uniformExpect S g := by
  rw [uniformExpect_eq_finset_sum hS f, uniformExpect_eq_finset_sum hS g]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun x hx => hfg x (hS.mem_toFinset.mp hx)

/-- Finite Cauchy–Schwarz uniform-integrability bound:
if `f ≥ 1` on `S` and `f = 1` whenever `P` holds, then
`uniformExpect S f - 1 ≤ √(uniformExpect S (f^2)) * √(1 - uniformProb S P)`. -/
theorem uniformExpect_sub_one_le_sqrt_sq_mul_sqrt_prob_not
    {α : Type*} {S : Set α} (hS : S.Finite) (hNE : S.Nonempty)
    {f : α → ℝ} (hge1 : ∀ x ∈ S, 1 ≤ f x)
    {P : α → Prop} (heq1 : ∀ x ∈ S, P x → f x = 1) :
    uniformExpect S f - 1 ≤
      Real.sqrt (uniformExpect S (fun x => (f x) ^ 2)) *
        Real.sqrt (1 - uniformProb S P) := by
  set W := hS.toFinset
  have hpos : (0 : ℝ) < (W.card : ℝ) := by
    obtain ⟨x, hx⟩ := hNE
    exact_mod_cast Finset.card_pos.mpr ⟨x, hS.mem_toFinset.mpr hx⟩
  let g : α → ℝ := fun x => if ¬ P x then 1 else 0
  have hdiff_eq :
      (∑ x ∈ W, (f x - 1)) = ∑ x ∈ W, (f x - 1) * g x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hPx : P x
    · simp [g, hPx, heq1 x (hS.mem_toFinset.mp hx) hPx]
    · simp [g, hPx]
  have hdiff_nonneg : 0 ≤ ∑ x ∈ W, (f x - 1) * g x := by
    refine Finset.sum_nonneg fun x hx => mul_nonneg ?_ ?_
    · linarith [hge1 x (hS.mem_toFinset.mp hx)]
    · dsimp [g]; split_ifs <;> norm_num
  have hcs :
      (∑ x ∈ W, (f x - 1) * g x) ^ 2 ≤
        (∑ x ∈ W, (f x - 1) ^ 2) * (∑ x ∈ W, (g x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq W (fun x => f x - 1) g
  have hsq_le : (∑ x ∈ W, (f x - 1) ^ 2) ≤ ∑ x ∈ W, (f x) ^ 2 := by
    refine Finset.sum_le_sum fun x hx => ?_
    have h1 : 1 ≤ f x := hge1 x (hS.mem_toFinset.mp hx)
    nlinarith
  have hg_sq : (∑ x ∈ W, (g x) ^ 2) = ((W.filter fun x => ¬ P x).card : ℝ) := by
    have hrew : ∀ x, (g x) ^ 2 = if ¬ P x then (1 : ℝ) else 0 := fun x => by
      dsimp [g]; split_ifs <;> norm_num
    simp_rw [hrew, Finset.sum_boole]
  have hprod_le :
      (∑ x ∈ W, (f x - 1) * g x) ^ 2 ≤
        (∑ x ∈ W, (f x) ^ 2) * ((W.filter fun x => ¬ P x).card : ℝ) := by
    refine hcs.trans ?_
    rw [hg_sq]
    exact mul_le_mul_of_nonneg_right hsq_le (Nat.cast_nonneg _)
  have hsqrt_le :
      (∑ x ∈ W, (f x - 1) * g x) ≤
        Real.sqrt (∑ x ∈ W, (f x) ^ 2) *
          Real.sqrt ((W.filter fun x => ¬ P x).card : ℝ) := by
    rw [← Real.sqrt_sq hdiff_nonneg, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.sqrt_le_sqrt hprod_le
  -- Divide by `W.card`.
  have hLHS : uniformExpect S f - 1 = (∑ x ∈ W, (f x - 1)) / (W.card : ℝ) := by
    rw [uniformExpect_eq_finset_sum hS f, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, sub_div, div_self hpos.ne']
  have hRHS1 :
      Real.sqrt (uniformExpect S (fun x => (f x) ^ 2)) =
        Real.sqrt (∑ x ∈ W, (f x) ^ 2) / Real.sqrt (W.card : ℝ) := by
    rw [uniformExpect_eq_finset_sum hS (fun x => (f x) ^ 2),
        Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hRHS2 :
      Real.sqrt (1 - uniformProb S P) =
        Real.sqrt ((W.filter fun x => ¬ P x).card : ℝ) / Real.sqrt (W.card : ℝ) := by
    rw [one_sub_uniformProb_eq_not hS hNE P, Real.sqrt_div (Nat.cast_nonneg _)]
  rw [hLHS, hdiff_eq, hRHS1, hRHS2, div_mul_div_comm, Real.mul_self_sqrt hpos.le]
  exact div_le_div_of_nonneg_right hsqrt_le hpos.le

/-- General exponential-moment convergence theorem:
if `Δ ≥ 0` on finite nonempty spaces `S X`, `P(Δ = 0) → 1`, and `E[exp(2u Δ)]` is eventually
bounded above by a constant `M`, then `E[exp(u Δ)] → 1`. -/
theorem uniformExpect_exp_tendsto_one_of_prob_one_and_bound
    {α : Type*} (S : ℝ → Set α) (Δ : α → ℝ) {u : ℝ} (hu : 0 < u)
    (hFin : ∀ᶠ X : ℝ in atTop, (S X).Finite)
    (hNE : ∀ᶠ X : ℝ in atTop, (S X).Nonempty)
    (hNonneg : ∀ᶠ X : ℝ in atTop, ∀ x ∈ S X, 0 ≤ Δ x)
    (hProb : Tendsto (fun X : ℝ => uniformProb (S X) (fun x => Δ x = 0)) atTop (𝓝 1))
    (hBound : ∃ M : ℝ, ∀ᶠ X : ℝ in atTop,
      uniformExpect (S X) (fun x => Real.exp (2 * u * Δ x)) ≤ M) :
    Tendsto (fun X : ℝ => uniformExpect (S X) (fun x => Real.exp (u * Δ x)))
      atTop (𝓝 1) := by
  obtain ⟨M, hM⟩ := hBound
  have hhi : Tendsto
      (fun X : ℝ => 1 + Real.sqrt (max M 0) * Real.sqrt (1 - uniformProb (S X) (fun x => Δ x = 0)))
      atTop (𝓝 1) := by
    have hsub : Tendsto (fun X : ℝ => 1 - uniformProb (S X) (fun x => Δ x = 0)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hProb
    have hsq : Tendsto
        (fun X : ℝ => Real.sqrt (1 - uniformProb (S X) (fun x => Δ x = 0))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsub
    have hmul : Tendsto
        (fun X : ℝ => Real.sqrt (max M 0) * Real.sqrt (1 - uniformProb (S X) (fun x => Δ x = 0)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := Real.sqrt (max M 0))).mul hsq
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hmul
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (1 : ℝ))) hhi ?_ ?_
  · filter_upwards [hFin, hNE, hNonneg] with X hFX hNEX hNN
    exact one_le_uniformExpect hFX hNEX fun x hx =>
      Real.one_le_exp (mul_nonneg hu.le (hNN x hx))
  · filter_upwards [hFin, hNE, hNonneg, hM] with X hFX hNEX hNN hMX
    have hcs := uniformExpect_sub_one_le_sqrt_sq_mul_sqrt_prob_not hFX hNEX
      (f := fun x => Real.exp (u * Δ x))
      (fun x hx => Real.one_le_exp (mul_nonneg hu.le (hNN x hx)))
      (P := fun x => Δ x = 0)
      (fun x _ h0 => by simp [h0])
    have hsq_eq :
        uniformExpect (S X) (fun x => (Real.exp (u * Δ x)) ^ 2) =
          uniformExpect (S X) (fun x => Real.exp (2 * u * Δ x)) := by
      congr 1
      ext x
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [hsq_eq] at hcs
    have hsqrt_le :
        Real.sqrt (uniformExpect (S X) (fun x => Real.exp (2 * u * Δ x))) ≤
          Real.sqrt (max M 0) :=
      Real.sqrt_le_sqrt (hMX.trans (le_max_left M 0))
    have hmul_le := mul_le_mul_of_nonneg_right hsqrt_le
      (Real.sqrt_nonneg (1 - uniformProb (S X) (fun x => Δ x = 0)))
    linarith

/-! ## 2. Reduction of `Statement.TheoremCyclicExpMoments` -/

/-- General reduction of locked `Statement.TheoremCyclicExpMoments E p` from:
- `TheoremSimultaneousStability E p (Multiplicative (ZMod p.val))` (giving probability `→ 1`
  for both rank stability and `p^∞`-Selmer corank stability at `H = ⊥`),
- finiteness and eventual nonemptiness of `MarkedSpace`,
- nonnegativity of rank and corank jumps, and
- a dominating random variable `B` with uniformly bounded exponential moments `E[exp(v * B)] ≤ M`. -/
theorem theoremCyclicExpMoments_of_stability_and_exp_bound
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (hKW : ∀ φ : MarkedExt (Multiplicative (ZMod p.val)),
      ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hNE : ∀ᶠ X : ℝ in atTop, (MarkedSpace (Multiplicative (ZMod p.val)) X).Nonempty)
    (hStab : TheoremSimultaneousStability E p (Multiplicative (ZMod p.val)))
    (B : MarkedExt (Multiplicative (ZMod p.val)) → ℝ)
    (hRankGe : ∀ φ : MarkedExt (Multiplicative (ZMod p.val)),
      (Module.rank ℤ ((variety E).Point ℚ)).toNat ≤
        (Module.rank ℤ ((variety E).Point (fixedField φ))).toNat)
    (hCorankGe : ∀ φ : MarkedExt (Multiplicative (ZMod p.val)),
      (SAV.Selmer.corank p.val ((variety E).SelInf ℚ p.val)).toNat ≤
        (SAV.Selmer.corank p.val ((variety E).SelInf (fixedField φ) p.val)).toNat)
    (hRankDom : ∀ φ : MarkedExt (Multiplicative (ZMod p.val)),
      ((Module.rank ℤ ((variety E).Point (fixedField φ))).toNat : ℝ) -
        ((Module.rank ℤ ((variety E).Point ℚ)).toNat : ℝ) ≤ B φ)
    (hCorankDom : ∀ φ : MarkedExt (Multiplicative (ZMod p.val)),
      ((SAV.Selmer.corank p.val ((variety E).SelInf (fixedField φ) p.val)).toNat : ℝ) -
        ((SAV.Selmer.corank p.val ((variety E).SelInf ℚ p.val)).toNat : ℝ) ≤ B φ)
    (hExpBound : ∀ v : ℝ, 0 < v → ∃ M : ℝ, ∀ᶠ X : ℝ in atTop,
      uniformExpect (MarkedSpace (Multiplicative (ZMod p.val)) X)
        (fun φ => Real.exp (v * B φ)) ≤ M) :
    TheoremCyclicExpMoments E p := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let G := Multiplicative (ZMod p.val)
  have hFin : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Finite :=
    Eventually.of_forall (markedSpace_finite hKW)
  have hProbRank :
      Tendsto (fun X : ℝ => uniformProb (MarkedSpace G X) (fun φ =>
        ((Module.rank ℤ ((variety E).Point (fixedField φ))).toNat : ℝ) -
          ((Module.rank ℤ ((variety E).Point ℚ)).toNat : ℝ) = 0))
        atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hStab (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [hFin] with X hFX
      refine uniformProb_mono hFX fun φ _ hφ => ?_
      have hbot : Module.rank ℤ ((variety E).Point (fixedField φ)) =
          Module.rank ℤ ((variety E).Point ℚ) := (hφ ⊥).2.1
      rw [hbot, sub_self]
    · filter_upwards [hFin, hNE] with X hFX hNEX
      rw [uniformProb_eq_finset_card_div hFX]
      have hpos : (0 : ℝ) < (hFX.toFinset.card : ℝ) := by
        obtain ⟨x, hx⟩ := hNEX
        exact_mod_cast Finset.card_pos.mpr ⟨x, hFX.mem_toFinset.mpr hx⟩
      rw [div_le_one hpos]
      exact_mod_cast Finset.card_filter_le _ _
  have hProbCorank :
      Tendsto (fun X : ℝ => uniformProb (MarkedSpace G X) (fun φ =>
        ((SAV.Selmer.corank p.val ((variety E).SelInf (fixedField φ) p.val)).toNat : ℝ) -
          ((SAV.Selmer.corank p.val ((variety E).SelInf ℚ p.val)).toNat : ℝ) = 0))
        atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hStab (tendsto_const_nhds (x := (1 : ℝ))) ?_ ?_
    · filter_upwards [hFin] with X hFX
      refine uniformProb_mono hFX fun φ _ hφ => ?_
      have hbot : SAV.Selmer.corank p.val ((variety E).SelInf (fixedField φ) p.val) =
          SAV.Selmer.corank p.val ((variety E).SelInf ℚ p.val) := (hφ ⊥).2.2.1
      rw [hbot, sub_self]
    · filter_upwards [hFin, hNE] with X hFX hNEX
      rw [uniformProb_eq_finset_card_div hFX]
      have hpos : (0 : ℝ) < (hFX.toFinset.card : ℝ) := by
        obtain ⟨x, hx⟩ := hNEX
        exact_mod_cast Finset.card_pos.mpr ⟨x, hFX.mem_toFinset.mpr hx⟩
      rw [div_le_one hpos]
      exact_mod_cast Finset.card_filter_le _ _
  intro u hu
  obtain ⟨M, hM⟩ := hExpBound (2 * u) (by positivity)
  constructor
  · refine uniformExpect_exp_tendsto_one_of_prob_one_and_bound
      (MarkedSpace G)
      (fun φ => ((Module.rank ℤ ((variety E).Point (fixedField φ))).toNat : ℝ) -
        ((Module.rank ℤ ((variety E).Point ℚ)).toNat : ℝ))
      hu hFin hNE ?_ hProbRank ?_
    · refine Eventually.of_forall fun X φ _ => ?_
      have hle : ((Module.rank ℤ ((variety E).Point ℚ)).toNat : ℝ) ≤
          ((Module.rank ℤ ((variety E).Point (fixedField φ))).toNat : ℝ) := by
        exact_mod_cast hRankGe φ
      linarith
    · refine ⟨M, ?_⟩
      filter_upwards [hFin, hM] with X hFX hMX
      exact (uniformExpect_mono hFX fun φ _ =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hRankDom φ) (by positivity))).trans hMX
  · refine uniformExpect_exp_tendsto_one_of_prob_one_and_bound
      (MarkedSpace G)
      (fun φ =>
        ((SAV.Selmer.corank p.val ((variety E).SelInf (fixedField φ) p.val)).toNat : ℝ) -
          ((SAV.Selmer.corank p.val ((variety E).SelInf ℚ p.val)).toNat : ℝ))
      hu hFin hNE ?_ hProbCorank ?_
    · refine Eventually.of_forall fun X φ _ => ?_
      have hle : ((SAV.Selmer.corank p.val ((variety E).SelInf ℚ p.val)).toNat : ℝ) ≤
          ((SAV.Selmer.corank p.val ((variety E).SelInf (fixedField φ) p.val)).toNat : ℝ) := by
        exact_mod_cast hCorankGe φ
      linarith
    · refine ⟨M, ?_⟩
      filter_upwards [hFin, hM] with X hFX hMX
      exact (uniformExpect_mono hFX fun φ _ =>
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hCorankDom φ) (by positivity))).trans hMX

/-- Under `SAV.Corollary1_10` (Mordell–Weil finiteness + `corank p (SelInf K p) = rank ℤ (E(K))`),
monotonicity of `.toNat` ranks and equality of rank and corank jumps are discharged automatically! -/
theorem theoremCyclicExpMoments_of_stability_and_cor10
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (hCor10 : SAV.Corollary1_10)
    (hKW : ∀ φ : MarkedExt (Multiplicative (ZMod p.val)),
      ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hNE : ∀ᶠ X : ℝ in atTop, (MarkedSpace (Multiplicative (ZMod p.val)) X).Nonempty)
    (hStab : TheoremSimultaneousStability E p (Multiplicative (ZMod p.val)))
    (B : MarkedExt (Multiplicative (ZMod p.val)) → ℝ)
    (hRankDom : ∀ φ : MarkedExt (Multiplicative (ZMod p.val)),
      ((Module.rank ℤ ((variety E).Point (fixedField φ))).toNat : ℝ) -
        ((Module.rank ℤ ((variety E).Point ℚ)).toNat : ℝ) ≤ B φ)
    (hExpBound : ∀ v : ℝ, 0 < v → ∃ M : ℝ, ∀ᶠ X : ℝ in atTop,
      uniformExpect (MarkedSpace (Multiplicative (ZMod p.val)) X)
        (fun φ => Real.exp (v * B φ)) ≤ M) :
    TheoremCyclicExpMoments E p := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have hCorankEqRank : ∀ (K : Type) [Field K] [NumberField K],
      SAV.Selmer.corank p.val ((variety E).SelInf K p.val) =
        Module.rank ℤ ((variety E).Point K) := by
    intro K _ _
    obtain ⟨_, _, ⟨κK, hκK, _⟩, ⟨ρK, hρK, _⟩, hK⟩ := hCor10 ℚ (variety E) K p.val
    exact (hK κK ρK hκK hρK).2.2.2.1
  have hRankGe : ∀ φ : MarkedExt (Multiplicative (ZMod p.val)),
      (Module.rank ℤ ((variety E).Point ℚ)).toNat ≤
        (Module.rank ℤ ((variety E).Point (fixedField φ))).toNat := by
    intro φ
    let F := fixedField φ
    have hMW_F : Module.Finite ℤ ((variety E).Point F) := (hCor10 ℚ (variety E) F p.val).1
    have hlt_F : Module.rank ℤ ((variety E).Point F) < Cardinal.aleph0 :=
      Module.rank_lt_aleph0 ℤ ((variety E).Point F)
    let hlin : (variety E).Point ℚ →ₗ[ℤ] (variety E).Point F :=
      ((variety E).map (IsScalarTower.toAlgHom ℚ ℚ F)).toIntLinearMap
    have hinj : Function.Injective hlin := fun x y h =>
      (variety E).map_injective (IsScalarTower.toAlgHom ℚ ℚ F) h
    have hrank_le : Module.rank ℤ ((variety E).Point ℚ) ≤
        Module.rank ℤ ((variety E).Point F) :=
      LinearMap.rank_le_of_injective hlin hinj
    exact Cardinal.toNat_le_toNat hrank_le hlt_F
  refine theoremCyclicExpMoments_of_stability_and_exp_bound E p hKW hNE hStab B hRankGe
    (fun φ => by rw [hCorankEqRank ℚ, hCorankEqRank (fixedField φ)]; exact hRankGe φ)
    hRankDom
    (fun φ => by rw [hCorankEqRank ℚ, hCorankEqRank (fixedField φ)]; exact hRankDom φ)
    hExpBound

end ECPoints.Conductor

#print axioms ECPoints.Conductor.uniformExpect_sub_one_le_sqrt_sq_mul_sqrt_prob_not
#print axioms ECPoints.Conductor.uniformExpect_exp_tendsto_one_of_prob_one_and_bound
#print axioms ECPoints.Conductor.theoremCyclicExpMoments_of_stability_and_exp_bound
#print axioms ECPoints.Conductor.theoremCyclicExpMoments_of_stability_and_cor10
