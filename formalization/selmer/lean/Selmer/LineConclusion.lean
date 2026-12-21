import Selmer.LineRecording

/-!
# The nonsplit quotient-line estimate

An end-to-end finite bound after conditioning on the retained data.
The comparison input tests arbitrary class events in bounded-degree
extensions, with support and continuity. The exact correction uses
the original local profile and the original residual dimension.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Line
open Module Fintype Filter Primitive Trials
open scoped Classical

variable {Γ : Type} {k R Ω Ω' H I S : Type*} [Group Γ] [Field k]
  [AddCommGroup R] [Module k R] {A : Plane Γ k} {X : Classes A R} {N : Γ → Filter Γ}
  [Fintype Ω] [Fintype Ω'] (B : Process Ω H Γ) (μ : Law Ω) (ν : Law Ω')

namespace Process

/-- The known support and cyclotomic quotient may vary between histories.
The old finite quotient records the action and fixed characters. -/
def Inputs (X : Classes A R) (N : Γ → Filter Γ) (m : ℕ) (ε : ℚ) : Prop :=
  ∀ t < m, ∀ a, B.good t a → B.ok t a →
    ∃ (G C : Type) (_ : Group G) (_ : Finite G) (_ : CommGroup C)
      (ρ : Γ →* G) (η : Γ →* C) (inertia : Γ → Prop) (degree : ℕ),
      (∀ g h, ρ g = ρ h → A.l g = A.l h ∧ A.m g = A.m h ∧ A.b g = A.b h ∧
        η g = η h ∧ X.rep X.z g = X.rep X.z h) ∧
      Nat.card G * Nat.card k ≤ degree ∧ LC₁ N ρ ∧
      (∀ u, inertia u → ρ u = 1 ∧ ∀ r, X.rep r u = 0) ∧
      A.Determinant η ∧ A.Cyclotomic η (X.rep X.z) ∧
      (∀ b, B.seen t b = B.seen t a → A.Width η (B.fr t b)) ∧
      B.Comparison μ A η N inertia degree ε t a

variable [Fintype k]

theorem estimates {m : ℕ} {ε : ℚ}
    (lc : ∀ r, LC₁ N (X.rep r)) (h : B.Inputs μ X N m ε) :
    B.Estimates X μ m ε := by
  intro r _ t ht a old ok
  obtain ⟨G,C,gr,fin,cg,ρ,η,inertia,d,eq,bound,hρ,support,det,cyc,width,cmp⟩ :=
    h t ht a (fun i hi => (old i hi).1) ok
  let M : Record A η (X.rep X.z) (X.rep r) G :=
    ⟨ρ,fun g h e => (eq g h e).1,fun g h e => (eq g h e).2.1,
      fun g h e => (eq g h e).2.2.1,fun g h e => (eq g h e).2.2.2.1,
      fun g h e => (eq g h e).2.2.2.2,X.closed r⟩
  exact B.realize μ M bound hρ (lc r) (fun u hu =>
    ⟨(support u hu).1,(support u hu).2 r⟩) det cyc width cmp

end Process

/-- Only fixed-place data and the level are used after the width-one
count and the signed fixed-place excess have been recorded. -/
def prediction (X : Classes A R) (high : Prop) (fixed : Submodule k R)
    (n : ℕ) (bad : ℤ) : ℤ :=
  n + (bad - 2 * h0 A.m) +
    2 * (if (∀ g, A.m g = 1) ∧ high ∧ X.z ∈ fixed then 1 else 0)

variable {L V U Z T : Type*}
  [AddCommGroup L] [Module k L] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U] [AddCommGroup Z] [Module k Z]
  [AddCommGroup T] [Module k T] {i : L →ₗ[k] V} {j : V →ₗ[k] R}
  [FiniteDimensional k U] [FiniteDimensional k T] [FiniteDimensional k L]
  [FiniteDimensional k V] [FiniteDimensional k R]
  [Fintype H] [Fintype I] [Fintype k]

/-- Nonasymptotic form of the nonsplit correction. The gap r is a
surplus of effective width-one tests over the *upper bound* for the
initial dimension. Exceptional histories, transfer error and absence
of the low-level witness are charged separately. -/
theorem correction_bound (Y : Global X N i j) (D : Ω' → Diagram i j U Z T)
    (P : Places S Γ N) (ns : A.Nonsplit) (distinct : ∃ c, A.l c ≠ A.m c)
    (prime : PrimeField k) (odd : (2 : k) ≠ 0)
    (pt : ∀ a, (D a).PT)
    (inj : (∀ g, A.m g = 1) → InjectiveH₂ P A.l)
    (localLift : ∀ a, ∀ x ∈ (D a).SM, Liftable A P (X.rep x))
    (n d : Ω' → ℕ) (bad : Ω' → ℤ) (E : ∀ a, (D a).Euler A (n a) (d a) (bad a))
    (high : Prop) (fixed : Ω' → Submodule k R)
    (cycl : (∀ g, A.m g = 1) → X.z ≠ 0)
    (lost : Ω' → Prop)
    (profile : ∀ a, ¬ lost a → Nonempty (Profile X (D a).SM (fixed a) high))
    {m r : ℕ} (f : Ω' → Fin m → Γ) (tests : ∀ a t, Test X (D a).SM (f a t))
    (τ : I → Γ) (base : Submodule k R)
    (unram : ∀ x, (∀ i, X.rep x (τ i) = 0) → x ∈ base)
    (gap : finrank k base + card I + r ≤ m)
    {ε δ : ℚ} (pos : 0 ≤ ε) (small : (m : ℚ) * ((card k : ℚ)*ε) ≤ 1/2)
    (adapt : B.Adapted m) (analytic : B.Inputs μ X N m ε)
    (transfer : B.Transfer μ ν f δ) :
    ν.mass (fun a => (d a : ℤ) ≠ prediction X high (fixed a) (n a) (bad a)) ≤
      ν.mass lost + (μ.mass (fun a => ¬ B.good m a) + 2 / (card k : ℚ)^r + δ) := by
  have elim := B.actual X μ ν f ns distinct prime pos adapt (B.estimates μ Y.lcX analytic)
    transfer τ base unram (fun a => (D a).SM) tests
  refine le_trans (ν.union (B := lost) (C := fun a => ¬ (D a).SM ≤ X.line) ?_)
    (add_le_add_left (elim.trans ?_) _)
  · intro a fail
    by_cases h : lost a
    · exact Or.inl h
    right
    intro inside
    obtain ⟨C⟩ := profile a h
    have eq := (D a).corrected Y P ns (pt a) odd inj (localLift a) inside (E a)
    apply fail
    unfold prediction
    simpa only [Profile.criterion X C cycl] using eq
  · apply add_le_add_right
    apply add_le_add_left
    exact surplus (by exact_mod_cast (show 1 ≤ card k from card_pos)) pos small gap

end Selmer.Line

#print axioms Selmer.Line.Process.estimates
#print axioms Selmer.Line.correction_bound
