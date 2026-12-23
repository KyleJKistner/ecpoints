import MRField.Moment

/-!
# Cost of changing both the cutoff and the local weights
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace MRField.Euler
open Finset Real Filter
open scoped Classical
variable {V : Type} {q w : V → ℝ} {D : Finset V} {A c H X : ℝ}

variable {T U M : ℝ} {g a : V → ℝ}

structure Control (q w : V → ℝ) (D : Finset V) (X T A U : ℝ) : Prop where
  upper : Upper q w D A
  large : 1 < X
  scale : 1 ≤ T
  pos : 0 < U
  estimate : X * harmonic q w D ≤ U * (mass q w D X * log X)

theorem controls (q w : V → ℝ) (ha : 0 < A) (hc : 0 < c) (ht : 1 ≤ T) (x : ℝ) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ X : ℝ in atTop, ∀ D : Finset V,
      Upper q w D A → (∀ v ∈ D, q v ≤ T*X) →
      (∀ y, x ≤ y → y ≤ X → c * y ≤ theta q w D y) →
      Control q w D X T A U := by
  obtain ⟨U,hu,low⟩ := scaled_lower q w ha hc x
  refine ⟨U,hu,?_⟩
  filter_upwards [low,eventually_ge_atTop T,eventually_gt_atTop 1]
    with X hlow htx hx D u hD hl
  exact ⟨u,hx,ht,hu,hlow D u (fun v hv => (hD v hv).trans
    ((mul_le_mul_of_nonneg_right htx (zero_lt_one.trans hx).le).trans_eq (sq X).symm)) hl⟩

theorem theta_compare (hq : ∀ v, 1 ≤ q v) (h : ∀ v ∈ D, g v ≤ w v) (x : ℝ) :
    theta q g D x ≤ theta q w D x :=
  sum_le_sum fun v hv => mul_le_mul_of_nonneg_right (h v (mem_below.mp hv).1)
    (log_nonneg (hq v))

theorem Upper.shrink (u : Upper q w D A) (hs : ∀ v ∈ D, 0 ≤ g v ∧ g v ≤ w v) :
    Upper q g D A :=
  ⟨u.size,fun _ h => (hs _ h).1,u.pos, fun x hx =>
    (theta_compare u.one (fun _ h => (hs _ h).2) x).trans (u.bound x hx)⟩

theorem harmonic_decrease (u : Upper q w D A) (hm : 0 ≤ M)
    (hw : ∀ v ∈ D, w v ≤ M) (hg : ∀ v ∈ D, 0 ≤ g v)
    (ha : ∀ v ∈ D, 0 ≤ a v) (h : ∀ v ∈ D, a v + g v ≤ w v) :
    harmonic q a D ≤ harmonic q w D * exp (-(reciprocal q g D / (1+M))) := by
  rw [reciprocal,sum_div,← sum_neg_distrib,exp_sum,harmonic,harmonic,← prod_mul_distrib]
  apply prod_le_prod₀
  · exact fun v hv => add_nonneg zero_le_one (div_nonneg (ha _ hv) (u.positive v).le)
  intro v hv
  have hp := u.positive v
  have hw' := u.nonneg v hv
  have hq := (div_le_self hw' (u.one v)).trans (hw v hv)
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _)
    (by positivity : 0 ≤ 1 + w v / q v))
  have he := div_nonneg (div_nonneg (hg v hv) hp.le) (by positivity : 0 ≤ 1 + M)
  have hh := mul_le_mul_of_nonneg_right (add_le_add (le_refl 1) hq) he
  rw [mul_div_cancel₀ _ (by positivity : 1+M ≠ 0)] at hh
  have ht := div_le_div_of_nonneg_right (h v hv) hp.le
  rw [add_div] at ht
  linarith

namespace Control
variable (b : Control q w D X T A U)
include b

theorem le : X ≤ T*X := le_mul_of_one_le_left (zero_lt_one.trans b.large).le b.scale

theorem transfer {F B z : ℝ} (hf : 0 ≤ F) (hb : 0 ≤ B)
    (h : F * log (T*X) ≤ B * (T*X * harmonic q w D) * exp z) :
    F ≤ (B*T*U) * exp z * mass q w D X := by
  apply le_of_mul_le_mul_right _ (log_pos b.large)
  have ht := zero_lt_one.trans_le b.scale
  calc
    _ ≤ F * log (T*X) := mul_le_mul_of_nonneg_left (log_le_log
      (zero_lt_one.trans b.large) b.le) hf
    _ ≤ _ := h
    _ = (B*T*exp z) * (X * harmonic q w D) := by ring
    _ ≤ (B*T*exp z) * (U * (mass q w D X * log X)) :=
      mul_le_mul_of_nonneg_left b.estimate (by positivity)
    _ = _ := by ring

theorem compare {B z : ℝ} (ua : Upper q a D B)
    (h : harmonic q a D ≤ harmonic q w D * exp z) :
    mass q a D (T*X) ≤ ((B+1)*T*U) * exp z * mass q w D X := by
  have hp := ua.pos
  have ht := (zero_lt_one.trans b.large).trans_le b.le
  apply b.transfer (mass_nonneg ua.nonneg q _) (by positivity)
  exact (ua.upper ht).trans ((mul_le_mul_of_nonneg_left h
      (by positivity : 0 ≤ (B+1)*(T*X))).trans_eq (by ring))

theorem tail {B : Finset V} (hb : B ⊆ D) (t r : ℝ) {P : Finset V → Prop}
    (he : ∀ s ∈ window q D (T*X), P s → r ≤ t * count B s) :
    event q w D (T*X) P ≤ (((exp t + 1)*A + 1)*T*U) *
      exp ((exp t - 1)*mean q w B - r) * mass q w D X := by
  have ha := b.upper.pos
  exact b.transfer (event_nn b.upper _ _) (by positivity)
    (moment b.upper (b.large.trans_le b.le) hb t r he)

end Control
end MRField.Euler
#print axioms MRField.Euler.Control.compare
#print axioms MRField.Euler.Control.tail
