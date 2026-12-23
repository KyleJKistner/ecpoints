import MRChecks.Columns
import MRChecks.Reserve
import MRChecks.Sparse
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The surviving histories in prime sampling

Use t = log log X, a = η/2. A scalar cell is counted by a
bounded-degree quotient. The inverse mass of a feasible column, the
number of rows, and the scalar modulus together cost at most exp(A t²).
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Prime
open Filter Real MRChecks.Fourier MRChecks.Columns
open scoped Topology BigOperators

def raw (a c t : ℝ) := exp (-(c * exp (a * t)))
def bill (A a c t : ℝ) := exp (A * t^2) * raw a c t

/-- The normalized discrepancy still beats any fixed power of log log X. -/
theorem paid (A a c : ℝ) (ha : 0 < a) (hc : 0 < c) (j : ℕ) :
    Tendsto (fun t => t^j * bill A a c t) atTop (𝓝 0) := by
  have lim : Tendsto (fun t => a * t) atTop atTop :=
    tendsto_id.const_mul_atTop ha
  have big := (Real.tendsto_mul_exp_add_div_pow_atTop c 0 2 hc).comp lim
  apply squeeze_zero' _ _ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    unfold bill raw
    positivity
  filter_upwards [big.eventually (eventually_ge_atTop ((A+1)/a^2)),
    eventually_gt_atTop (1:ℝ)] with t hex ht
  change (A+1)/a^2 ≤ (c * exp (a*t) + 0) / (a*t)^2 at hex
  have tp : 0 < t := by linarith
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg tp.le _)
  unfold bill raw
  rw [← exp_add, Real.exp_le_exp]
  have comp : (A+1) * t^2 ≤ c * exp (a*t) := by
    rw [add_zero, le_div_iff₀ (by positivity : 0 < (a*t)^2)] at hex
    convert hex using 1
    field_simp
  nlinarith

theorem eventually_small (A a c : ℝ) (ha : 0 < a) (hc : 0 < c)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ t in atTop, bill A a c t < 1 ∧ bill A a c t ≤ δ := by
  have h : Tendsto (bill A a c) atTop (𝓝 0) := by
    simpa using paid A a c ha hc 0
  exact (h.eventually (gt_mem_nhds zero_lt_one)).and (h.eventually (ge_mem_nhds hd))

variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq I] {n : ℕ} [NeZero n]

/-- Input at one retained history. The model need only be constant
within the prescribed column, not across the other columns. -/
structure Counts (G I : Type) [Fintype G] [Fintype I] [DecidableEq I]
    (n : ℕ) [NeZero n] (A a c t : ℝ) where
  empirical : G → (I → ZMod n) → ℝ
  model : G → (I → ZMod n) → ℝ
  r : I → ZMod n
  scalar : ∀ g w u, |Scalar.column (fun b => empirical g b - model g b) w u| ≤ raw a c t
  ok : ∀ g b, 0 ≤ empirical g b
  pos : 0 < weight model r
  same : ∀ g h, model g r = model h r
  size : 2 * ((Fintype.card G : ℝ) * n) ≤ exp (A * t^2) * weight model r

variable {A a c t δ : ℝ} (e : Counts G I n A a c t)

theorem cost :
    2 * (Fintype.card G * (n * raw a c t)) ≤ bill A a c t * weight e.model e.r := by
  have h := mul_le_mul_of_nonneg_right e.size (show 0 ≤ raw a c t by unfold raw; positivity)
  unfold bill
  convert h using 1 <;> ring

/-- This constructs the evidence used in Columns.experiment without a
growing-degree Chebotarev estimate or an assumption on the joint law. -/
def certify (small : bill A a c t < 1) (budget : bill A a c t ≤ δ) :
    Column G δ where
  A := I → ZMod n
  empirical := e.empirical
  model := e.model
  chosen := e.r
  err := n * raw a c t
  scalar := Scalar.tests _ _ _ e.scalar
  nonneg := e.ok
  nonempty := e.pos
  constant := e.same
  small := by
    have h := (cost e).trans_lt (mul_lt_of_lt_one_left e.pos small)
    linarith [e.pos]
  cost := (cost e).trans (mul_le_mul_of_nonneg_right budget e.pos.le)

theorem joint (small : bill A a c t < 1) :
    (∑ g, |law e.empirical e.r g - 1 / (Fintype.card G : ℝ)|) ≤ bill A a c t :=
  Columns.close (certify e small le_rfl)

open MRChecks.Sampling MRChecks.Masked
variable {p : ℕ} [Fact p.Prime] {B : Type} [Fintype B]

/-- The doubled-grid prime test at a single finite conductor bound.
Each history can have a different group and a different list of readings.
Its weight is the pre-exposure weight of that history. -/
theorem experiment (T : Trial p) (L : B → Law p)
    [DecidableEq (mixture L).Ω] (read : Input T → Option (mixture L).Ω)
    (P : B → Type) [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    (w : B → ℝ) (hw : ∀ i, 0 ≤ w i) (size : (∑ i, w i) ≤ 1)
    (count : ∀ i, Counts (L i).Ω (P i) n A a c t)
    (small : bill A a c t < 1) (budget : bill A a c t ≤ δ)
    (actual : ∀ i g, frequency T (mixture L) read ⟨i,g⟩ =
      w i * law (count i).empirical (count i).r g)
    (ideal : ∀ i g, (L i).prob g = w i / (Fintype.card (L i).Ω : ℝ))
    (mark : ∀ x s, read x = some s → T.label x = (mixture L).label s)
    (scores : ∀ x s, read x = some s → T.residual x = (mixture L).score s)
    (r : ℝ) (bad : (𝔼 x, |discard T (mixture L) read x|) ≤ r + δ) :
    Approximation.FiniteTest p T.dirs.length (correlation T) r δ := by
  have pos : 0 ≤ bill A a c t := by unfold bill raw; positivity
  exact Columns.experiment T L read w hw size (pos.trans budget)
    (fun i => certify (count i) small budget) actual ideal mark scores r bad

/-- At the reserved split position there is no conditioning on a vector.
After restricting to its fixed type, only one scalar combination is
needed per test. All coordinates may be used by the bounded event. -/
theorem labels {Ω U : Type} [Fintype Ω] [Nonempty Ω] [Fintype U]
    (model : Ω → I → ZMod n) (actual : U → I → ZMod n)
    (offset : I → ZMod n) (f : (I → ZMod n) → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (trans : ∀ x, x ∈ Translation.translations model)
    (scalar : ∀ w u, |Scalar.column
      (fun b => Reserve.prob actual b - Reserve.prob model b) w u| ≤ raw a c t)
    (size : (Fintype.card (I → ZMod n) : ℝ) * n ≤ exp (A*t^2)) :
    |(𝔼 s, f (offset - actual s)) - 𝔼 x, f x| ≤ bill A a c t := by
  have h := Scalar.tests (fun _ : Unit => Reserve.prob actual)
    (fun _ => Reserve.prob model) _ (fun _ => scalar)
  apply (Reserve.replace model actual offset f hf trans _ (h ())).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right size (by unfold raw; positivity)

end MRChecks.Prime
#print axioms MRChecks.Prime.labels
#print axioms MRChecks.Prime.experiment
#print axioms MRChecks.Prime.paid
#print axioms MRChecks.Prime.joint
