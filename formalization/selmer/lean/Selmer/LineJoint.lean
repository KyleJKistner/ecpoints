import Selmer.LineLaw
import Selmer.LineRetained
import Selmer.LineFixedField

/-!
# Conditional Poisson comparison for the nonsplit Selmer dimension

This theorem passes from the count law to the law of the dimension.
The field estimates concern only the surviving one-class quotients.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Module Fintype Filter Primitive Trials
open scoped Classical

variable {Γ : Type} {k R Ω Ω' H I S Λ : Type*} [Group Γ] [Field k]
  [AddCommGroup R] [Module k R] {A : Plane Γ k} {X : Classes A R} {N : Γ → Filter Γ}

variable {L V U Z T : Type*}
  [AddCommGroup L] [Module k L] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U] [AddCommGroup Z] [Module k Z]
  [AddCommGroup T] [Module k T] {i : L →ₗ[k] V} {j : V →ₗ[k] R}

variable [Fintype k] {m : ℕ}
variable [Fintype Ω] [Fintype Ω'] (B : Process Ω H Γ) (μ : Law Ω) (ν : Law Ω')
  [FiniteDimensional k U] [FiniteDimensional k T] [FiniteDimensional k L]
  [FiniteDimensional k V] [FiniteDimensional k R] [Fintype H] [Fintype I]


variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [Fintype Λ]

set_option maxHeartbeats 2500000 in
theorem poisson_bound (Y : Global X N i j) (D : Ω' → Diagram i j U Z T)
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
    (adapt : B.Adapted m) (analytic : B.FixedInputs μ X N m ε)
    (transfer : ν.mass (fun a => Process.escaped X m (W.read a)) ≤
      μ.mass (fun a => Process.escaped X m (B.read m a)) + δ)
    {b η : F} (M : Poisson.Independent Λ b)
    (count : M.CountEstimate ν retain (W.count A) η) :
    (∀ a, m ≤ W.count A a ∧ W.count A a ≤ d a + C.bound + 2) ∧
    M.CountEstimate ν retain d
      (((ν.mass lost + (μ.mass (fun a => ¬ B.good m a) + 2 / (card k : ℚ)^r + δ) : ℚ) : F)
        + η + ((C.bound + 2 : ℕ) : F) * (1/b)) := by
  have step := B.fixed_estimates μ prime odd Y.lcX analytic
  obtain ⟨size,ptwise,err⟩ := retained_bound B μ ν Y D P ns distinct prime odd pt inj localLift
    C retain W d raw high cycl lost profile tests τ base unram gap pos small adapt step transfer
  refine ⟨ptwise,M.transfer ν retain (W.count A) d (C.shift X high) ?_ count err⟩
  intro l
  simpa only [Nat.cast_add,Nat.cast_ofNat] using size l

end Selmer.Line
#print axioms Selmer.Line.poisson_bound
