import MRField.DigitBook

/-! # Transfer the exact face equations to both lattices of the stabilized book -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace MRField.FinitePair
open MRChecks MRChecks.Power MRChecks.Scored Submodule Arrays
open scoped Classical
variable {k l colors n : ℕ} {R G Γ I : Type} [CommRing R] {π : R}
    {M N : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (M i)] [∀ i, Module R (N i)]
    {X : Fin k → Type}

variable (i : I) [Finite (M i ⧸ multiples π l (M i))]
    [Finite (N i ⧸ multiples π l (N i))]
    (x : ∀ i, Fin colors → (∀ j, X j) → G → M i)
    (y : ∀ i, Fin colors → (∀ j, X j) → G → N i)
    (paint : (∀ j, X j) → Γ) (test : ℕ → List (Sigma X) → Bool)
local notation "m₀" => record π l colors M N x y paint test
local notation "D" => ledger (π := π) (l := l) (M := M) (N := N) k colors i


variable [Mul G]

def Fits {U : Type} [AddCommGroup U] [Module R U] (π : R) (l : ℕ)
    (ρ : G → Module.End R U) (f : (∀ i, X i) → G → U)
    (H : Finset (Fin k)) (z : Sampling.Uniform.Grid X 2) :=
  ∃ u : G → Finset (Fin k) → U, Equation ρ π l H u ∧
    ∀ I ⊆ H, coefficient π f I (Sequence.node z ∅) (fun j => z j.val 1) = fun g => u g I

theorem book_cover (ρ : G → Module.End R (M i)) (σ : G → Module.End R (N i))
    (t : Table k (Book π l colors M N)) (c : Fin colors) (B : Set (Fin k))
    (supply : ∀ (H : Finset (Fin k)), ↑H ⊆ B → ∀ v ∈ t H, ∃ z,
      Sequence.faceValue (m₀) z H = v ∧ (∀ I ⊆ H, Sequence.faceValue (m₀) z I ∈ t I) ∧
      Fits π l ρ (x i c) H z ∧ Fits π l σ (y i c) H z) :
    Data.Covered ρ σ (D) t c B := by
  intro H h v hv
  obtain ⟨z,rfl,lo,⟨u,eq,hu⟩,⟨w,eq',hw⟩⟩ := supply H h v hv
  have pair (I : Finset (Fin k)) (hi : I ⊆ H) :=
    record_on (l := l) i x y paint test c z I _ _ (hu I hi) (hw I hi)
  exact ⟨u,w,eq,eq',pair H (Finset.Subset.refl _),fun I hi => ⟨_,lo I hi,pair I hi⟩⟩

end MRField.FinitePair
#print axioms MRField.FinitePair.book_cover
