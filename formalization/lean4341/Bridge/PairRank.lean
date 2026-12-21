import Bridge.OneClass
import Mathlib.Algebra.Order.Field.Basic

/-!
# Recovering every rank test from two-class vanishing tests

The localization target has dimension two. For a matrix A, the
fraction x of classes vanishing is q^(-rank A). At the three possible
values of x a quadratic polynomial represents any test of the rank.
The two moments are averages of single and paired vanishing tests.
No factor in the error estimate depends on the old dimension.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ECPoints.PairRank
open Selmer.WidthTwo ECPoints.OneClass Fintype
open scoped Classical

variable {α β Ω : Type*}

def avg [Fintype β] (f : β → ℚ) : ℚ := (∑ x, f x) / card β

def gap [Fintype α] [Fintype Ω] (μ : Ω → ℚ) (A : Ω → α) : (α → ℚ) →ₗ[ℚ] ℚ where
  toFun f := (∑ ω, μ ω * f (A ω)) - avg f
  map_add' f g := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,avg,add_div]; ring
  map_smul' a f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,avg]
    simp_rw [mul_left_comm (μ _) a]
    rw [← Finset.mul_sum,← Finset.mul_sum]
    ring

theorem gap_const [Fintype α] [Nonempty α] [Fintype Ω] {μ : Ω → ℚ} (A : Ω → α)
    (norm : ∑ ω, μ ω = 1) (c : ℚ) :
    gap μ A (fun _ => c) = 0 := by
  change (∑ ω, μ ω * c) - (∑ _ : α, c) / card α = 0
  have h : (card α : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr card_pos.ne'
  rw [← Finset.sum_mul,norm,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp
  ring

/-- Averaging preserves the error of the individual tests. -/
theorem bound_avg [Fintype β] [Nonempty β]
    (D : (α → ℚ) →ₗ[ℚ] ℚ) (f : β → α → ℚ)
    {ε : ℚ} (test : ∀ x, |D (f x)| ≤ ε) :
    |D (fun a => avg (fun x => f x a))| ≤ ε := by
  have he : (fun a => avg (fun x => f x a)) = (card β : ℚ)⁻¹ • ∑ x, f x := by
    funext a
    simp [avg,Finset.sum_apply,div_eq_inv_mul]
  have hp : 0 < (card β : ℚ) := Nat.cast_pos.mpr card_pos
  rw [he,map_smul,map_sum,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),← div_eq_inv_mul,
    div_le_iff₀ hp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun x _ => test x).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]

variable {ι k : Type*} [Field k] [Fintype k] [Fintype ι]

def hit (x : ι → k) (A : ι → k × k) : ℚ :=
  if Fintype.linearCombination k A x = 0 then 1 else 0

def share (A : ι → k × k) : ℚ := avg (fun x => hit x A)

theorem share_rank (A : ι → k × k) : (card k : ℚ) ^ rk A * share A = 1 := by
  have hp : (card k : ℚ) ^ card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr card_pos.ne')
  change _ * (zeros A / (card (ι → k) : ℚ)) = _
  rw [card_fun,Nat.cast_pow,← mul_div_assoc,nullity,div_self hp]

variable (D : ((ι → k × k) → ℚ) →ₗ[ℚ] ℚ) {ε : ℚ}

/-- A pair may repeat, or include zero. Such tests cost at most one class. -/
def Paired (ε : ℚ) : Prop :=
  ∀ x y, |D (fun M => hit x M * hit y M)| ≤ ε

theorem moments (test : Paired D ε) :
    |D share| ≤ ε ∧ |D (fun M => share M ^ 2)| ≤ ε := by
  constructor
  · exact bound_avg D hit fun x => by
      have hx (M : ι → k × k) : hit 0 M = 1 := by simp [hit]
      simpa only [hx,mul_one] using test x 0
  · have he : (fun M : ι → k × k => share M ^ 2) =
        (fun M => avg fun x => avg fun y => hit x M * hit y M) := by
      funext M
      simp only [avg,share,div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul]
      ring
    rw [he]
    exact bound_avg D _ fun x => bound_avg D _ (test x)

def den (q : ℚ) := (q-1)*(q^2-1)
def coeff₀ (q : ℚ) (g : ℕ → ℚ) := (g 0 - g 2) / den q
def coeff₁ (q : ℚ) (g : ℕ → ℚ) := (g 1 - g 2) * q / (q-1)^2

theorem interpolate {q x : ℚ} {u : ℕ} (hq : 3 ≤ q) (hu : u ≤ 2)
    (hx : q^u * x = 1) (g : ℕ → ℚ) :
    g u = g 2 + coeff₀ q g * (q^3*x^2 - (q+q^2)*x + 1) +
      coeff₁ q g * ((1+q^2)*x - q^2*x^2 - 1) := by
  have h₁ : q - 1 ≠ 0 := by linarith
  have h₂ : q^2 - 1 ≠ 0 := by nlinarith
  have hn : q ≠ 0 := by linarith
  have he : x = 1 / q^u := (eq_div_iff (pow_ne_zero _ hn)).mpr ((mul_comm _ _).trans hx)
  rw [he]
  unfold coeff₀ coeff₁ den
  interval_cases u <;> field_simp <;> ring

theorem reconstruct (hq : 3 ≤ (card k : ℚ)) (mass : ∀ c : ℚ, D (fun _ => c) = 0)
    (g : ℕ → ℚ) :
    let q := (card k : ℚ)
    D (fun M => g (rk M)) =
      coeff₀ q g * (q^3 * D (fun M => share M^2) - (q+q^2)*D share) +
      coeff₁ q g * ((1+q^2)*D share - q^2 * D (fun M => share M^2)) := by
  let q := (card k : ℚ)
  let S : (ι → k × k) → ℚ := share
  let T := fun M => (S M)^2
  have he : (fun M : ι → k × k => g (rk M)) = (fun _ => g 2) +
      coeff₀ q g • (q^3 • T - (q+q^2) • S + (fun _ => 1)) +
      coeff₁ q g • ((1+q^2) • S - q^2 • T - (fun _ => 1)) := by
    funext M
    exact interpolate hq (rk_le M) (share_rank M) g
  rw [he]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,mass,zero_add,add_zero,sub_zero]
  rfl

def cost (q : ℚ) : ℚ :=
  2 / den q * (q^3 + (q + q^2)) + (2*q/(q-1)^2) * ((1+q^2) + q^2)

private theorem linear_bound {a b x y : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : |x| ≤ ε) (hy : |y| ≤ ε) :
    |a*x - b*y| ≤ (a+b)*ε := by
  rw [sub_eq_add_neg,add_mul]
  apply (abs_add_le _ _).trans
  rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

theorem error (hq : 3 ≤ (card k : ℚ)) (mass : ∀ c : ℚ, D (fun _ => c) = 0)
    (test : Paired D ε) (g : ℕ → ℚ) (hg : ∀ u, |g u| ≤ 1) :
    |D (fun M => g (rk M))| ≤ cost (card k) * ε := by
  let q := (card k : ℚ)
  have hq' : 3 ≤ q := hq
  have hp : 0 < q := by linarith
  have hd : 0 < den q := mul_pos (by linarith) (by nlinarith)
  have diff (n : ℕ) : |g n - g 2| ≤ 2 := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith [hg n,hg 2])
  have h₀ : |coeff₀ q g| ≤ 2 / den q := by
    rw [coeff₀,abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_right (diff 0) hd.le
  have h₁ : |coeff₁ q g| ≤ 2*q/(q-1)^2 := by
    rw [coeff₁,abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (sq_nonneg (q-1))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (diff 1) hp.le)
      (sq_nonneg _)
  obtain ⟨hs,ht⟩ := moments D test
  rw [reconstruct D hq mass g,cost,add_mul _ _ ε]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,mul_assoc (2 / _),mul_assoc (2 * _ / _)]
  apply add_le_add
  · exact mul_le_mul h₀ (linear_bound (by positivity : 0 ≤ q^3) (by positivity : 0 ≤ q+q^2) ht hs)
      (abs_nonneg _) (by positivity)
  · exact mul_le_mul h₁ (linear_bound (by positivity : 0 ≤ 1+q^2) (by positivity : 0 ≤ q^2) hs ht)
      (abs_nonneg _) (by positivity)

variable [Fintype Ω] (μ : Ω → ℚ) (A : Ω → ι → k × k)

theorem rank_test (hq : 3 ≤ (card k : ℚ)) (norm : ∑ ω, μ ω = 1)
    (test : Paired (gap μ A) ε) (g : ℕ → ℚ) (hg : ∀ u, |g u| ≤ 1) :
    |(∑ ω, μ ω * g (rk (A ω))) -
      (∑ M : ι → k × k, g (rk M)) / card (ι → k × k)| ≤ cost (card k) * ε :=
  error (gap μ A) hq (gap_const A norm) test g hg

/-- The exact step only needs paired vanishing estimates. All the label,
plane and localization inputs are those of the archived transition. -/
theorem transition {B : Type*} [AddGroup B] [Fintype B]
    (hq : 3 ≤ (card k : ℚ)) (norm : ∑ ω, μ ω = 1)
    (V : Ω → Type*) [∀ ω, AddCommGroup (V ω)] [∀ ω, Module k (V ω)]
    [∀ ω, FiniteDimensional k (V ω)]
    (L : ∀ ω, V ω →ₗ[k] Local k) (basis : ∀ ω, Module.Basis ι k ((U k).comap (L ω)))
    (π : Ω → (B →+ k)) (sur : ∀ ω, Function.Surjective (π ω))
    (dim : ∀ ω, Module.finrank k (LinearMap.range (L ω)) = 2)
    (iso : ∀ ω, Isotropic (LinearMap.range (L ω)))
    (test : Paired (gap μ (fun ω => columns (L ω) (basis ω))) ε)
    (f : ℕ → ℚ) (hf : ∀ d, |f d| ≤ 1) :
    |(∑ ω, μ ω * ((∑ b : B, f (Module.finrank k ((W (π ω b)).comap (L ω)))) / card B)) -
        P (card k) (P (card k) f) (card ι)| ≤ cost (card k) * ε :=
  localization_transfer μ V L basis π sur dim iso _ (rank_test μ _ hq norm test) f hf

end ECPoints.PairRank
#print axioms ECPoints.PairRank.transition
