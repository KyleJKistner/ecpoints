import Selmer.LineDimensions

/-!
# From the replacement law to the actual residual dimension

Only the event defined by the remaining width-one Frobenius tests is
transferred. Local conditions, auxiliary labels and the exceptional
cyclotomic witness are all evaluated in the original experiment.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Module Fintype Filter Primitive Trials
open scoped Classical

variable {Γ k R Ω Ω' H I : Type*} [Group Γ] [Field k] [AddCommGroup R] [Module k R]
  {A : Plane Γ k} (X : Classes A R)

/-- A tested place for all classes satisfying the given local conditions. -/
def Test (Q : Submodule k R) (g : Γ) : Prop :=
  ∃ (D : Type) (_ : Group D) (s : A.Site D), s.loc s.F = g ∧
    ∀ r ∈ Q, s.Projected (X.rep r)

theorem Test.zero {Q : Submodule k R} {g : Γ} (h : Test X Q g) {r : R} (hr : r ∈ Q) :
    X.rep r g = 0 := by
  obtain ⟨D,inst,s,rfl,t⟩ := h
  exact (s.test (t _ hr)).1

/-- The good-prime conditions split into the places imposing unramifiedness
and the active places with arbitrary linear tests in Frobenius/inertia
coordinates. At level one a single non-splitting width-one place suffices. -/
structure Profile (Q fixed : Submodule k R) (high : Prop) where
  active : Type
  fr : active → Γ
  inertia : active → Γ
  W : active → Submodule k (k × k)
  old : Submodule k R
  localize : ∀ r, r ∈ Q ↔ r ∈ fixed ∧ r ∈ old ∧
    ∀ a, (X.rep r (fr a),X.rep r (inertia a)) ∈ W a
  unram : X.z ∈ old
  inert : ∀ a, X.rep X.z (inertia a) = 0
  split : high → ∀ a, X.rep X.z (fr a) = 0
  witness : ¬ high → X.z ≠ 0 → ∃ g, X.rep X.z g ≠ 0 ∧ Test X Q g

theorem Profile.criterion {Q fixed : Submodule k R} {high : Prop} (C : Profile X Q fixed high)
    (cycl : (∀ g, A.m g = 1) → X.z ≠ 0) :
    X.z ≠ 0 ∧ X.z ∈ Q ↔ (∀ g, A.m g = 1) ∧ high ∧ X.z ∈ fixed := by
  constructor
  · rintro ⟨nz,h⟩
    refine ⟨X.trivial nz,?_,((C.localize _).mp h).1⟩
    by_contra lo
    obtain ⟨g,ne,t⟩ := C.witness lo nz
    exact ne (Test.zero X t h)
  · rintro ⟨tr,hi,h⟩
    refine ⟨cycl tr,(C.localize _).mpr ⟨h,C.unram,fun a => ?_⟩⟩
    rw [C.inert,C.split hi]
    exact (C.W a).zero_mem

namespace Process
variable [Fintype k] [FiniteDimensional k R] [Fintype Ω] [Fintype Ω'] [Fintype H]
  (B : Process Ω H Γ) (μ : Law Ω) (ν : Law Ω') {m : ℕ} (f : Ω' → Fin m → Γ)

/-- The test event is the only information required of the comparison
with the original measure. There is no support event on its left side. -/
def Transfer (δ : ℚ) : Prop := ∀ E : (Fin m → Γ) → Prop,
  ν.mass (fun a => E (f a)) ≤ μ.mass (fun a => E (B.read m a)) + δ

variable [Fintype I]

theorem actual (ns : A.Nonsplit) (distinct : ∃ c, A.l c ≠ A.m c)
    (prime : PrimeField k) {ε : ℚ} (pos : 0 ≤ ε) (adapt : B.Adapted m)
    (step : B.Estimates X μ m ε) {δ : ℚ} (transfer : B.Transfer μ ν f δ)
    (τ : I → Γ) (base : Submodule k R)
    (unram : ∀ r, (∀ i, X.rep r (τ i) = 0) → r ∈ base)
    (Q : Ω' → Submodule k R) (tests : ∀ a i, Test X (Q a) (f a i)) :
    ν.mass (fun a => ¬ Q a ≤ X.line) ≤
      μ.mass (fun a => ¬ B.good m a) +
        (card k : ℚ)^(finrank k base + card I) * (1 / (card k : ℚ) + ε)^m + δ := by
  have e := B.eliminate X μ ns distinct prime pos adapt step
  have h := transfer (escaped X m)
  have le : ν.mass (fun a => ¬ Q a ≤ X.line) ≤ ν.mass (fun a => escaped X m (f a)) := by
    apply ν.mono
    intro a bad
    by_contra no
    exact bad (fun r hr => by
      by_contra outside
      exact no ⟨r,outside,fun i => Test.zero X (tests a i) hr⟩)
  refine le.trans (h.trans ?_)
  apply add_le_add_right
  refine e.trans ?_
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ card k from card_pos))
      (X.initial_bound τ base unram))
    (pow_nonneg (add_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) pos) _)

end Process

/-- The product of the one-step relative errors costs at most two. -/
theorem product_error {u : ℚ} (pos : 0 ≤ u) (m : ℕ) (small : (m : ℚ)*u ≤ 1/2) :
    (1+u)^m ≤ 2 := by
  have h (n : ℕ) : (1+u)^n * (1 - n*u) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, Nat.cast_succ]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (add_nonneg zero_le_one pos) n)) ih
      have e := mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℚ) n) zero_le_one) (sq_nonneg u)
      linarith only [e]
  have e := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1 - (m : ℚ)*u by linarith)
    (pow_nonneg (add_nonneg zero_le_one pos) m)
  linarith only [h m,e]

theorem surplus {p ε : ℚ} (hp : 1 ≤ p) (pos : 0 ≤ ε) {m n r : ℕ}
    (small : (m : ℚ)*(p*ε) ≤ 1/2) (gap : n+r ≤ m) :
    p^n * (1/p+ε)^m ≤ 2 / p^r := by
  have pp : 0 < p := zero_lt_one.trans_le hp
  rw [le_div_iff₀ (pow_pos pp r),mul_right_comm,← pow_add]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp gap)
    (pow_nonneg (add_nonneg (div_nonneg zero_le_one pp.le) pos) _)) ?_
  rw [← mul_pow,mul_add,mul_one_div,div_self pp.ne']
  exact product_error (mul_nonneg pp.le pos) m small

end Selmer.Line
#print axioms Selmer.Line.Test.zero
#print axioms Selmer.Line.Profile.criterion
#print axioms Selmer.Line.Process.actual
#print axioms Selmer.Line.surplus
