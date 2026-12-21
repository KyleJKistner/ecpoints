import Bridge.ProcyclicMarginsDichotomy
import Bridge.ProcyclicMarginsFilter

/-!
# Both frequency limits on a single varying sample

The hypothesis is exactly the two-count conclusion with a separate
pair of tests for each width and cyclic inertia subgroup.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Margin
open Filter Finset
open scoped Topology Classical


open ECPoints.Conductor ECPoints.PowerLocal.Conditioning
variable {X : Type} {Ω : X → Type} [∀ x, Finite (Ω x)] {l : Filter X}

theorem joint_limit {f g : (Σ x, Ω x) → ℝ} {a b : ℝ}
    (both : ∀ {δ : ℝ}, 0 < δ → Tendsto (fun x => prob (fun y : Ω x =>
      δ ≤ |f ⟨x,y⟩ - a| ∨ δ ≤ |g ⟨x,y⟩ - b|)) l (𝓝 0)) :
    Tendsto f (typical Ω l) (𝓝 a) ∧ Tendsto g (typical Ω l) (𝓝 b) := by
  rw [sample_limit,sample_limit]
  constructor
  · exact fun _ h => squeeze_zero (fun _ => prob_nonneg _) (fun _ =>
      prob_le fun _ h => Or.inl h) (both h)
  · exact fun _ h => squeeze_zero (fun _ => prob_nonneg _) (fun _ =>
      prob_le fun _ h => Or.inr h) (both h)

variable {G : Type} [CommGroup G] [Fintype G]
    {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {T : X → ℝ}

theorem both_frequencies {D S : Subgroup G → ℕ → (Σ x, Ω x) → ℝ}
    (both : ∀ {C : Subgroup G}, C ∈ cyclicSubgroups G → ∀ {n},
      Nat.card C = p.val^(n+1) → ∀ (d : ℕ) {δ : ℝ}, 0 < δ →
      Tendsto (fun x => prob (fun y : Ω x =>
        δ ≤ |D C d ⟨x,y⟩ / T x - Harmonic.rate E p n d| ∨
        δ ≤ |S C d ⟨x,y⟩ / T x - 19 * Harmonic.rate E p n d / 20|)) l (𝓝 0)) :
    Frequencies (typical Ω l) (fun y => T y.1) E p D 1 ∧
    Frequencies (typical Ω l) (fun y => T y.1) E p S (19/20) := by
  have h (C) (hC : C ∈ cyclicSubgroups G) (n) (hn : Nat.card C = p.val^(n+1)) (d) :=
    joint_limit (f := fun y : Sigma Ω => D C d y / T y.1)
      (g := fun y : Sigma Ω => S C d y / T y.1)
      (a := Harmonic.rate E p n d) (b := 19 * Harmonic.rate E p n d / 20)
      (l := l) (both hC hn d)
  constructor
  · intro C hc n hn d
    rw [one_mul]
    exact (h C hc n hn d).1
  · intro C hc n hn d
    rw [div_mul_eq_mul_div]
    exact (h C hc n hn d).2

end ECPoints.Curve.Sampling.Moments.Counts.Margin

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.joint_limit
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.both_frequencies
