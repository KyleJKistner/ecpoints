import Bridge.Path

/-!
# From two arithmetic tests per independent pair to a full exposure

On each surviving cell the distribution of the new height is obtained
by drawing a prime, then a uniform label. The relaxed space can vary with
the prime. The only required comparisons with a random localization map
are single and paired vanishing probabilities.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ECPoints.Path
open Selmer.WidthTwo ECPoints.PairRank Fintype Module
open scoped Classical

variable {Ω T k ι B : Type*} [Fintype T] [Field k] [Fintype k] [Fintype ι]
    [AddGroup B] [Fintype B] {s : Finset Ω} {μ : Ω → ℚ}
    {before after : Ω → Prop} {old new : Ω → ℕ} {ε : ℚ}

theorem paired_cell (hq : 3 ≤ (card k : ℚ)) (pos : ∀ ω ∈ s, 0 ≤ μ ω)
    (active : ∀ ω ∈ s, before ω ∧ after ω) (height : ∀ ω ∈ s, old ω = card ι)
    (ν : T → ℚ) (V : T → Type*) [∀ t, AddCommGroup (V t)] [∀ t, Module k (V t)]
    [∀ t, FiniteDimensional k (V t)]
    (L : ∀ t, V t →ₗ[k] Local k) (basis : ∀ t, Basis ι k ((U k).comap (L t)))
    (π : T → (B →+ k)) (sur : ∀ t, Function.Surjective (π t))
    (dim : ∀ t, finrank k (LinearMap.range (L t)) = 2)
    (iso : ∀ t, Isotropic (LinearMap.range (L t)))
    (tests : Tests ν (fun t => columns (L t) (basis t)) ε)
    (labels : ∀ g : ℕ → ℚ, (∑ ω ∈ s, μ ω * g (new ω)) =
      (∑ ω ∈ s, μ ω) * ∑ t, ν t *
        ((∑ b, g (finrank k ((W (π t b)).comap (L t)))) / card B)) :
    Cell μ (card k) (cost (card k) * ε) 2 s before after old new := by
  refine Or.inr (Or.inr ⟨active,?_⟩)
  intro g hg
  have hu := transition ν hq tests.unit V L basis π sur dim iso tests.paired g
    (fun n => by rw [abs_of_nonneg (hg n).1]; exact (hg n).2)
  have he : (∑ ω ∈ s, μ ω * ((P (card k))^[2] g) (old ω)) =
      (∑ ω ∈ s, μ ω) * P (card k) (P (card k) g) (card ι) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ω hω
    rw [height ω hω]
    rfl
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,labels,he,← mul_sub,abs_mul,
    abs_of_nonneg (Finset.sum_nonneg pos),mul_comm]
  exact mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg pos)

theorem cost_nonneg (q : ℚ) (hq : 3 ≤ q) : 0 ≤ cost q := by
  have hp : 0 < q := by linarith
  have hd : 0 < den q := mul_pos (by linarith) (by nlinarith)
  unfold cost
  positivity

end ECPoints.Path
#print axioms ECPoints.Path.paired_cell
