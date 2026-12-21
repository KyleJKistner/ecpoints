import Bridge.ProcyclicSamplingTypeBias
import Bridge.ProcyclicSamplingLabelsToCounts

/-!
# A single retained row for the effective count formula

Each type c in A has projected order p^(k c). The three finite sets
are the positive-inertia candidates of width one, width two, and
selected width one respectively. The label vector can also include
other primes with unused labels.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

/-- A retained row using a uniform comparison label. Only the
coordinates in the union of the three sets are used in the hits. -/
structure Panel {C : Type*} (p : Nat.Primes) (a : ℕ) (A : Finset C) (L : Type) where
  U : Finset Nat.Primes
  label : L ≃ Reading p a U
  kind : U → C
  active : ∀ i, kind i ∈ A
  one : Finset U
  two : Finset U
  selected : Finset U
  subset : selected ⊆ one

namespace Panel
variable {C : Type*} {p : Nat.Primes} {a : ℕ} {A : Finset C}
    {L : Type} [Fintype L]
variable (R : Panel p a A L) (k : C → ℕ)
def hit := succeeds p a R.U R.label (fun i => k (R.kind i))
def tally (I : Finset R.U) := successes I (R.hit k)
def expected (I : Finset R.U) := ∑ i ∈ I, portion p a (k (R.kind i))

abbrev n₁ := R.tally k R.one
abbrev n₂ := R.tally k R.two
abbrev m := R.tally k R.selected
abbrev nominal := R.expected k R.selected

omit [Fintype L] in
theorem selected_le (g : L) : R.m k g ≤ R.n₁ k g :=
  successes_mono R.subset g


def rate (p : Nat.Primes) (a : ℕ) (k : C → ℕ) (c : C) := portion p a (k c)

theorem rate_pos (p : Nat.Primes) (a : ℕ) (k : C → ℕ) (c : C) :
    0 < rate p a k c :=
  div_pos (pow_pos (Nat.cast_pos.mpr p.property.pos) _) (pow_pos (Nat.cast_pos.mpr p.property.pos) _)

theorem test (hk : ∀ c ∈ A, k c ≤ a) (I : Finset R.U) :
    Thin (counting L) (R.tally k I) (R.expected k I) := by
  obtain ⟨h₁,h₂⟩ := labels_tests p a R.U R.label
    (fun i => k (R.kind i)) (fun i => hk _ (R.active i)) I
  exact thin_tests (fun i _ => (rate_pos p a k (R.kind i)).le) h₁ h₂

theorem regular (hk : ∀ c ∈ A, k c ≤ a) :
    Regular (counting L) (R.n₁ k) (R.n₂ k) (R.m k)
      (R.expected k R.one) (R.expected k R.two) (R.nominal k) :=
  ⟨R.test k hk _, R.test k hk _, R.test k hk _⟩

abbrev widths (T e : ℝ) :=
  TypeWindows p.val R.one R.two R.selected R.kind T e

omit [Fintype L] in
theorem accurate {T d ε : ℝ}
    (ok : ∀ c ∈ A, R.widths T d c)
    (small : d * ((∑ c ∈ A, rate p a k c : ℚ) : ℝ) ≤ ε/2) :
    Accurate p.val T (alpha p.val A (rate p a k)) ε
      (R.expected k R.one) (R.expected k R.two) (R.nominal k) :=
  type_windows R.active (fun c _ => (rate_pos p a k c).le) ok small

end Panel

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Panel.selected_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Panel.regular
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Panel.accurate
