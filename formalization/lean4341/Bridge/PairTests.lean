import Bridge.PairRank

/-!
# Arithmetic test list for the width-two transition

Only a single zero or the simultaneous zero of an independent pair
needs to be sampled. The uniform-model values are q⁻² and q⁻⁴.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ECPoints.PairRank
open Fintype Module
open scoped Classical

variable {ι Ω k : Type*} [Field k] [Fintype k] [Fintype ι]

theorem uniform_zero {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Fintype V] [Fintype W] [DecidableEq W]
    (f : V →ₗ[k] W) (sur : Function.Surjective f) :
    avg (fun x => if f x = 0 then 1 else 0) = 1 / card W := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top] at h
  have hc : card V = card W * card (LinearMap.ker f) := by
    rw [Module.card_eq_pow_finrank (K := k) (V := V),
        Module.card_eq_pow_finrank (K := k) (V := W),
        Module.card_eq_pow_finrank (K := k) (V := LinearMap.ker f),← pow_add,h]
  have hk : (∑ x : V, if f x = 0 then (1:ℚ) else 0) = card (LinearMap.ker f) := by
    rw [Finset.sum_boole,card_subtype]
    congr 2
    ext x
    simp
  rw [avg,hk,div_eq_div_iff (Nat.cast_ne_zero.mpr card_pos.ne')
    (Nat.cast_ne_zero.mpr card_pos.ne'),hc,Nat.cast_mul,one_mul,mul_comm]

def evaluate (x : ι → k) : (ι → k × k) →ₗ[k] (k × k) where
  toFun M := Fintype.linearCombination k M x
  map_add' A B := by
    simp [Fintype.linearCombination_apply,smul_add,Finset.sum_add_distrib]
  map_smul' a M := by
    simp only [Fintype.linearCombination_apply,Pi.smul_apply,RingHom.id_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

omit [Fintype k] in
theorem single (x : ι → k) (i : ι) (v : k × k) :
    evaluate x (Pi.single i v) = x i • v := by
  change Fintype.linearCombination k _ _ = _
  simp [Fintype.linearCombination_apply,Pi.single_apply,smul_ite]

omit [Fintype k] in
theorem evaluate_onto {x : ι → k} (hx : x ≠ 0) :
    Function.Surjective (evaluate x) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  intro v
  exact ⟨Pi.single i ((x i)⁻¹ • v), by rw [single,smul_inv_smul₀ (show x i ≠ 0 from hi)]⟩

omit [Fintype k] in
theorem pair_onto {x y : ι → k} (hx : x ≠ 0) (hy : ∀ a : k, y ≠ a • x) :
    Function.Surjective ((evaluate x).prod (evaluate y)) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  let a := y i / x i
  let z := y - a • x
  have hz : z ≠ 0 := sub_ne_zero.mpr (hy a)
  have zi : z i = 0 := by simp [z,a,div_mul_cancel₀ _ hi]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz
  change z j ≠ 0 at hj
  rintro ⟨v,w⟩
  let t := (z j)⁻¹ • (w - a • v)
  let M : ι → k × k := Pi.single i ((x i)⁻¹ • (v - x j • t)) + Pi.single j t
  have h₁ : evaluate x M = v := by
    unfold M
    rw [map_add,single,single,smul_inv_smul₀ hi,sub_add_cancel]
  have h₂ : evaluate z M = w - a • v := by
    unfold M t
    rw [map_add,single,single,zi,zero_smul,zero_add,smul_inv_smul₀ hj]
  have he : evaluate z M = evaluate y M - a • evaluate x M :=
    (map_sub (Fintype.linearCombination k M) y (a • x)).trans (by rw [map_smul]; rfl)
  rw [he,h₁] at h₂
  exact ⟨M,Prod.ext h₁ (sub_left_inj.mp h₂)⟩

theorem single_average {x : ι → k} (hx : x ≠ 0) :
    avg (hit x) = 1 / (card k : ℚ)^2 := by
  have h := uniform_zero (evaluate x) (evaluate_onto hx)
  rw [card_prod,Nat.cast_mul,← sq] at h
  exact h

theorem pair_average {x y : ι → k} (hx : x ≠ 0) (hy : ∀ a : k, y ≠ a • x) :
    avg (fun M => hit x M * hit y M) = 1 / (card k : ℚ)^4 := by
  let T := (evaluate x).prod (evaluate y)
  have he : (fun M => hit x M * hit y M) = (fun M => if T M = 0 then (1:ℚ) else 0) := by
    funext M
    have h : T M = 0 ↔ evaluate x M = 0 ∧ evaluate y M = 0 := Prod.ext_iff
    simp only [h]
    change (if evaluate x M = 0 then 1 else 0) * (if evaluate y M = 0 then 1 else 0) = _
    by_cases hx' : evaluate x M = 0 <;> simp [hx']
  rw [he,uniform_zero T (pair_onto hx hy)]
  simp only [card_prod,Nat.cast_mul]
  ring

variable [Fintype Ω] (μ : Ω → ℚ) (A : Ω → ι → k × k) (ε : ℚ)

structure Tests : Prop where
  nonneg : 0 ≤ ε
  unit : ∑ ω, μ ω = 1
  one : ∀ x : ι → k, x ≠ 0 →
    |(∑ ω, μ ω * hit x (A ω)) - 1 / (card k : ℚ)^2| ≤ ε
  two : ∀ x y : ι → k, x ≠ 0 → (∀ a : k, y ≠ a • x) →
    |(∑ ω, μ ω * (hit x (A ω) * hit y (A ω))) - 1 / (card k : ℚ)^4| ≤ ε

variable {μ A ε}

theorem Tests.paired (test : Tests μ A ε) : Paired (gap μ A) ε := by
  have he (x : ι → k) (hx : x ≠ 0) : |gap μ A (hit x)| ≤ ε := by
    change |(∑ ω, μ ω * hit x (A ω)) - avg (hit x)| ≤ ε
    rw [single_average hx]
    exact test.one x hx
  have hz (M : ι → k × k) : hit 0 M = 1 := by simp [hit]
  intro x y
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      simp only [hz,mul_one,gap_const A test.unit,abs_zero]
      exact test.nonneg
    · simpa only [hz,one_mul] using he y hy
  by_cases hy : ∀ a : k, y ≠ a • x
  · change |(∑ ω, μ ω * (hit x (A ω) * hit y (A ω))) -
        avg (fun M => hit x M * hit y M)| ≤ ε
    rw [pair_average hx hy]
    exact test.two x y hx hy
  · push Not at hy
    obtain ⟨a,rfl⟩ := hy
    have hp : (fun M => hit x M * hit (a • x) M) = hit x := by
      funext M
      by_cases h : Fintype.linearCombination k M x = 0 <;> simp [hit,h]
    rw [hp]
    exact he x hx

end ECPoints.PairRank
#print axioms ECPoints.PairRank.Tests.paired
