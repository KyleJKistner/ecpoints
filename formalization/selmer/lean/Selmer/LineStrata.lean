import Selmer.LineJoint
import Selmer.LineRelative

/-!
# Averaging before the Poisson comparison

A retained stratum may have its own relaxed space, number of tests,
adaptive experiment and error. The caller identifies the single
profile-dependent shift across strata. We impose no count law on a
particular stratum. Discarded strata pay exactly their mass.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Module Fintype Filter Primitive Trials
open scoped Classical

variable {Λ Ω₀ : Type*} [Fintype Ω₀] (μ₀ : Law Ω₀)
  (retain₀ : Ω₀ → Λ) (n₀ d₀ : Ω₀ → ℕ) (s : Λ → ℤ) (cell : Ω₀ → Prop)

inductive Slice : ℚ → Prop
  | discard : Slice (μ₀.mass cell)
  | tested {Γ k R Ω Ω' H I S L V U Z T : Type} [Group Γ] [Field k]
    [AddCommGroup R] [Module k R] {A : Plane Γ k} {X : Classes A R} {N : Γ → Filter Γ}
    [AddCommGroup L] [Module k L] [AddCommGroup V] [Module k V]
    [AddCommGroup U] [Module k U] [AddCommGroup Z] [Module k Z]
    [AddCommGroup T] [Module k T] {i : L →ₗ[k] V} {j : V →ₗ[k] R}

    [Fintype k] {m : ℕ}
    [Fintype Ω] [Fintype Ω'] (B : Process Ω H Γ) (μ : Law Ω) (ν : Law Ω')
    [FiniteDimensional k U] [FiniteDimensional k T] [FiniteDimensional k L]
    [FiniteDimensional k V] [FiniteDimensional k R] [Fintype H] [Fintype I]


    (Y : Global X N i j) (D : Ω' → Diagram i j U Z T)
    (P : Places S Γ N) (ns : A.Nonsplit) (distinct : ∃ c, A.l c ≠ A.m c)
    (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (pt : ∀ a, (D a).PT)
    (inj : (∀ g, A.m g = 1) → InjectiveH₂ P A.l)
    (localLift : ∀ a, ∀ x ∈ (D a).SM, Liftable A P (X.rep x))
    (C : LocalProfile k R Λ) (retain : Ω' → Λ) (W : PrimeTable Ω' Γ m) (d : Ω' → ℕ)
    (raw : ∀ a, LocallyComputed A N C W a (retain a) (D a) (d a))
    (high : Prop) (cycl : (∀ g, A.m g = 1) → X.z ≠ 0)
    (lost : Ω' → Prop)
    (profile : ∀ a, ¬ lost a → Nonempty (Profile X (D a).SM (C.fixed (retain a)) high))
    (tests : ∀ a t, Test X (D a).SM (W.read a t))
    (τ : I → Γ) (base : Submodule k R)
    (unram : ∀ x, (∀ i, X.rep x (τ i) = 0) → x ∈ base)
    {r : ℕ} (gap : finrank k base + card I + r ≤ m)
    {ε δ : ℚ} (pos : 0 ≤ ε) (small : (m : ℚ) * ((card k : ℚ)*ε) ≤ 1/2)
    (adapt : B.Adapted m) (analytic : B.RelativeInputs μ X N m ε)
    (transfer : ν.mass (fun a => Process.escaped X m (W.read a)) ≤
      μ.mass (fun a => Process.escaped X m (B.read m a)) + δ)
    (push : Ω' → Ω₀)
    (law : ∀ E : Ω₀ → Prop, μ₀.mass (fun a => cell a ∧ E a) =
      μ₀.mass cell * ν.mass (fun a => E (push a)))
    (fixed : ∀ a, s (retain₀ (push a)) = C.shift X high (retain a))
    (num : ∀ a, n₀ (push a) = W.count A a)
    (dim : ∀ a, d₀ (push a) = d a) :
    Slice (μ₀.mass cell *
      (ν.mass lost + (μ.mass (fun a => ¬ B.good m a) + 2 / (card k : ℚ)^r + δ)))


set_option maxHeartbeats 2500000 in
theorem slice_error {loss : ℚ} (h : Slice μ₀ retain₀ n₀ d₀ s cell loss) :
    μ₀.mass (fun a => cell a ∧ (d₀ a : ℤ) ≠ (n₀ a : ℤ) + s (retain₀ a)) ≤ loss := by
  cases h with
  | discard => exact μ₀.mono fun _ h => h.1
  | @tested Γ k R Ω Ω' H I S L V U Z T _ _ _ _ A X N _ _ _ _ _ _ _ _ _ _ i j _ m
      _ _ B μ ν _ _ _ _ _ _ _ Y D P ns distinct prime odd pt inj localLift C retain W d raw
      high cycl lost profile tests τ base unram r gap ε δ pos small adapt analytic transfer
      push law fixed num dim =>
    have step := B.relative_estimates μ prime odd Y.lcX analytic
    have err := (retained_bound B μ ν Y D P ns distinct prime odd pt inj localLift
      C retain W d raw high cycl lost profile tests τ base unram gap pos small adapt step transfer).2.2
    rw [law]
    simp only [fixed,num,dim]
    exact mul_le_mul_of_nonneg_left err (μ₀.mass_nonneg _)

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Fintype Λ]

theorem stratified {H : Type*} [Fintype H] (hist : Ω₀ → H) (err : H → ℚ)
    (cells : ∀ h, Slice μ₀ retain₀ n₀ d₀ s (fun a => hist a = h) (err h))
    {B : ℕ} (size : ∀ l, |s l| ≤ (B : ℤ))
    {b η : F} (M : Poisson.Independent Λ b)
    (count : M.CountEstimate μ₀ retain₀ n₀ η) :
    M.CountEstimate μ₀ retain₀ d₀ (((∑ h, err h : ℚ) : F) + η + (B : F) * (1/b)) :=
  M.average μ₀ hist retain₀ n₀ d₀ s size count err
    (fun h => slice_error μ₀ retain₀ n₀ d₀ s _ (cells h))

end Selmer.Line
#print axioms Selmer.Line.slice_error
#print axioms Selmer.Line.stratified
