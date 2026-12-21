import Selmer.WidthTwoSampling
import Selmer.Support
import Mathlib.FieldTheory.Finiteness

/-!
# Width-two drift with only individual class tests

A conditional upper bound on the vanishing probability of each
nonzero class suffices. Counting the kernel, including its zero vector,
controls every label at once. The tests need no joint law and the
weight can be unnormalized on each pre-exposure history.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ECPoints.OneClass
open Selmer.WidthTwo Module Fintype
open scoped Classical

variable {k ι Ω : Type*} [Field k] [Fintype k] [Fintype ι]

/-- The kernel size, as a rational number to allow arbitrary weights. -/
def zeros (A : ι → k × k) : ℚ :=
  ∑ x : ι → k, if Fintype.linearCombination k A x = 0 then 1 else 0

theorem nullity (A : ι → k × k) :
    (card k : ℚ) ^ rk A * zeros A = (card k : ℚ) ^ card ι := by
  let T := Fintype.linearCombination k A
  have e : card (LinearMap.ker T) = card k ^ finrank k (LinearMap.ker T) :=
    Module.card_eq_pow_finrank
  have h := T.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  have he : rk A = finrank k (LinearMap.range T) := by
    rw [rk, ← Fintype.range_linearCombination]
  have hx : zeros A = (card (LinearMap.ker T) : ℚ) := by
    rw [zeros,Finset.sum_boole]
    rw [Fintype.card_subtype]
    congr 2
    ext x
    simp [T]
  rw [he,hx,e,Nat.cast_pow,← pow_add,h]

omit [Field k] [Fintype k] in
/-- Pointwise estimate valid for all labels, including adversarial choices. -/
theorem multiplier {q : ℚ} (hq : 3 ≤ q) {h u : ℕ} (hu : u ≤ 2) (le : u ≤ h)
    (b c : k) {z : ℚ} (hz : q^u*z = q^h) :
    16*(q-1)*q^h * 2^nextHeight h u c b ≤
      2^h * (4*(q-1)*q^h + 15*(q^2*z - q^h)) := by
  have hq' : 0 < q := by linarith
  have hQ : 0 ≤ q^h := by positivity
  have ht : (0 : ℚ) ≤ 2^h := by positivity
  have hq1 : 0 ≤ q-1 := by linarith
  have hq3 : 0 ≤ q-3 := by linarith
  interval_cases u
  · simp only [pow_zero,one_mul] at hz
    subst z
    have hd : nextHeight h 0 c b ≤ h+2 := by
      unfold nextHeight
      split_ifs <;> omega
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by norm_num : (1 : ℚ) ≤ 2) hd) (by positivity)) ?_
    rw [pow_add]
    have hn := mul_nonneg (mul_nonneg (mul_nonneg ht hQ) hq1) hq3
    linarith only [hn]
  · have he : q^2*z = q*q^h := by rw [← hz]; ring
    rw [he,show nextHeight h 1 c b = h by simp [nextHeight]]
    linarith only [mul_nonneg (mul_nonneg ht hQ) hq1]
  · have he : (2:ℚ)^h = 2^(h-2)*4 := by
      calc
        (2:ℚ)^h = 2^((h-2)+2) := by rw [Nat.sub_add_cancel le]
        _ = 2^(h-2)*4 := by rw [pow_add]; norm_num
    rw [hz,show nextHeight h 2 c b = h-2 by simp [nextHeight],he]
    exact le_of_eq (by ring)

variable (s : Finset Ω) (μ : Ω → ℚ) (A : Ω → ι → k × k)

local notation "q" => (card k : ℚ)
local notation "h" => (card ι)

/-- Each field test concerns just one nonzero old class, with no
requirement on any joint density. The tolerance is 4(q-1)/(45q²). -/
def Single : Prop :=
  ∀ x : ι → k, x ≠ 0 →
    q^2 * (∑ ω ∈ s, if Fintype.linearCombination k (A ω) x = 0 then μ ω else 0) ≤
      (1 + 4/45 * (q-1)) * ∑ ω ∈ s, μ ω

theorem first_moment (hq : 3 ≤ q) (hμ : ∀ ω ∈ s, 0 ≤ μ ω) (test : Single s μ A) :
    q^2 * (∑ ω ∈ s, μ ω * zeros (A ω)) - q^h * (∑ ω ∈ s, μ ω) ≤
      ((q^2-1) + 4/45 * (q-1) * q^h) * ∑ ω ∈ s, μ ω := by
  let t := 1 + 4/45 * (q-1)
  let w := ∑ ω ∈ s, μ ω
  have hw : 0 ≤ w := Finset.sum_nonneg hμ
  let Z (x : ι → k) := ∑ ω ∈ s, if Fintype.linearCombination k (A ω) x = 0 then μ ω else 0
  have he : (∑ ω ∈ s, μ ω * zeros (A ω)) = ∑ x, Z x := by
    simp only [zeros,Finset.mul_sum,mul_ite,mul_one,mul_zero,Z]
    rw [Finset.sum_comm]
  have hZ (x : ι → k) : q^2 * Z x ≤ t*w + if x=0 then (q^2-1)*w else 0 := by
    split
    · subst x
      have hz : Z 0 = w := by simp [Z,w]
      rw [hz]
      dsimp [t]
      linarith only [mul_nonneg (by linarith : 0 ≤ q-1) hw]
    · rw [add_zero]
      exact test x ‹_›
  have hz := Finset.sum_le_sum (s := Finset.univ) fun x _ => hZ x
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,nsmul_eq_mul,Nat.cast_pow,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)] at hz
  rw [he]
  unfold t w at hz
  linarith only [hz]

private theorem gain {a : ℕ} {p : ℚ} (hp : 3 ≤ p) (ha : 0 < a) :
    3 * 2^a * (p+1) ≤ 8 * p^a := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have h₀ : 0 ≤ p := by linarith
  have h₁ : (2 : ℚ)^a ≤ p^a := pow_le_pow_left₀ (by norm_num) (by linarith) _
  rw [pow_succ,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ p+1 by linarith),
    mul_nonneg (sub_nonneg.mpr hp) (pow_nonneg h₀ a)]

theorem positive_step (hq : 3 ≤ q) (hh : 0 < h) (hμ : ∀ ω ∈ s, 0 ≤ μ ω)
    (test : Single s μ A) (b c : Ω → k) :
    (∑ ω ∈ s, μ ω * 2^nextHeight h (rk (A ω)) (c ω) (b ω)) ≤
      (2^h / 3 + 5/2) * (∑ ω ∈ s, μ ω) := by
  have hq' : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hw : 0 ≤ ∑ ω ∈ s, μ ω := Finset.sum_nonneg hμ
  have hu (ω : Ω) : rk (A ω) ≤ h := finrank_range_le_card _
  have step (ω : Ω) (hω : ω ∈ s) :
      16*(q-1)*q^h * (μ ω * 2^nextHeight h (rk (A ω)) (c ω) (b ω)) ≤
      2^h * (4*(q-1)*q^h * μ ω + 15*(q^2 * (μ ω * zeros (A ω)) - q^h * μ ω)) := by
    have m := multiplier hq (rk_le (A ω)) (hu ω) (b ω) (c ω) (nullity (A ω))
    linarith only [mul_le_mul_of_nonneg_left m (hμ ω hω)]
  have hm := Finset.sum_le_sum step
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib] at hm
  have ht := mul_le_mul_of_nonneg_left (first_moment s μ A hq hμ test)
    (by positivity : (0:ℚ) ≤ 2^h)
  have hg := mul_le_mul_of_nonneg_right (gain hq hh)
    (mul_nonneg hq1.le hw)
  apply le_of_mul_le_mul_left _ (show 0 < 16*(q-1)*q^h by positivity)
  linarith only [hm,ht,hg]

theorem step (hq : 3 ≤ q) (hμ : ∀ ω ∈ s, 0 ≤ μ ω) (test : Single s μ A)
    (b c : Ω → k) :
    (∑ ω ∈ s, μ ω * 2^nextHeight h (rk (A ω)) (c ω) (b ω)) ≤
      (2^h / 3 + 11/3) * (∑ ω ∈ s, μ ω) := by
  by_cases hh : h = 0
  · rw [hh,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ω hω
    have hd : nextHeight 0 (rk (A ω)) (c ω) (b ω) ≤ 2 := by
      unfold nextHeight
      split_ifs <;> omega
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hd).trans (by norm_num)) (hμ ω hω)
  · exact (positive_step s μ A hq (Nat.pos_of_ne_zero hh) hμ test b c).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg hμ))

/-- Instantiation with the actual matrices arising from localization.
The graph labels may depend on the sample in any way. -/
theorem localization (hq : 3 ≤ q) (hμ : ∀ ω ∈ s, 0 ≤ μ ω)
    (V : Ω → Type*) [∀ ω, AddCommGroup (V ω)] [∀ ω, Module k (V ω)]
    [∀ ω, FiniteDimensional k (V ω)] (L : ∀ ω, V ω →ₗ[k] Local k)
    (B : ∀ ω, Basis ι k ((U k).comap (L ω)))
    (dim : ∀ ω, finrank k (LinearMap.range (L ω)) = 2)
    (iso : ∀ ω, Isotropic (LinearMap.range (L ω)))
    (test : Single s μ (fun ω => columns (L ω) (B ω))) (b : Ω → k) :
    (∑ ω ∈ s, μ ω * 2^finrank k ((W (b ω)).comap (L ω))) ≤
      (2^h / 3 + 11/3) * (∑ ω ∈ s, μ ω) := by
  choose c hc using fun ω => jump (L ω) (B ω) (dim ω) (iso ω)
  simp_rw [hc]
  exact step s μ _ hq hμ test b c

end ECPoints.OneClass
#print axioms ECPoints.OneClass.localization
