import MRField.DigitBook

/-! # Two lower bounds from one actual entry in the book -/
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


variable [Group G] (ρ : G → Module.End R (M i)) (σ : G → Module.End R (N i))

theorem book_depth (z : ∀ j, X j) (a : regular π (M i)) (b : regular π (N i))
    (enough : Initial.enough π l n ρ) (enough' : Initial.enough π l n σ)
    (α β : G → R) (unit : ∀ g, IsUnit (α g)) (unit' : ∀ g, IsUnit (β g))
    (eq : ∀ c g h, x i c z (g*h) = x i c z g + α g • ρ g (x i c z h))
    (eq' : ∀ c g h, y i c z (g*h) = y i c z g + β g • σ g (y i c z h))
    (hx : ∀ c, ∃ g, x i c z g ∉ multiples π n (M i))
    (hy : ∀ c, ∃ g, y i c z g ∉ multiples π n (N i)) :
    Initial.covers (D).left ((m₀).value ∅ z (fun j => z j.val)) ∧
    Initial.covers (D).right ((m₀).value ∅ z (fun j => z j.val)) := by
  constructor
  · intro c
    change _ ≤ span R (Prod.fst '' (D).pairs c ∅ _)
    rw [record_at i x y paint test c z a b]
    exact first_seen ρ enough α unit _ _ (eq c) (hx c)
  intro c
  change _ ≤ span R (Prod.snd '' (D).pairs c ∅ _)
  rw [record_at i x y paint test c z a b]
  exact second_seen σ enough' β unit' _ _ (eq' c) (hy c)

end MRField.FinitePair
#print axioms MRField.FinitePair.book_depth
