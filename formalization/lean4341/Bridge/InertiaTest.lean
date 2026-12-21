import Bridge.Ramification
import Bridge.MarkedFamily
import Bridge.ResidualRank

/-!
# Single-field rank and point tests from marked ramification

The generating set may depend on which residue characteristic is omitted.
There are no excluded number fields and no residual-image assumption.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace ECPoints.Curve
open Reduction Ramification Stability
open OAI.NumberTheory.RankCircuits.XL.Reef

variable {G : Type*} [Group G] (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (F : Fields) [NumberField F] [IsGalois ℚ F] (σ : Gal(F/ℚ) ≃* G)

theorem ramified_iff (h : Generates E σ) :
    AllStable E F ↔ rank E ℚ = rank E F := by
  refine ⟨fun hs => hs.1.2.1,?_⟩
  intro hr
  have : Module.Finite ℤ (Pt (spread E F)) := finite_generation E F
  have hs := Ramification.onto E σ h hr
  have hh := (points_onto_iff E (IsScalarTower.toAlgHom ℚ ℚ F)).mpr hs
  exact ⟨stable_of_onto E ℚ F hh,
    fun B => stable_of_onto E ℚ B (intermediate (variety E) ℚ F hh B)⟩

theorem generated_test (h : Generates E σ) (q : ℕ) [Fact q.Prime] :
    AllStable E F ↔ ∃ j, Count.step (variety E) F q j < q^(rank E ℚ+1) := by
  rw [ramified_iff E F σ h, ← rank_le_iff]
  exact ⟨fun u => u.ge,fun u => le_antisymm (rank_mono E ℚ F) u⟩

theorem two_prime_test (X : Set G) (hX : Subgroup.closure X = ⊤)
    (h : ∀ x ∈ X, Twice E σ x) (q : ℕ) [Fact q.Prime] :
    AllStable E F ↔ ∃ j, Count.step (variety E) F q j < q^(rank E ℚ+1) :=
  generated_test E F σ (twice E σ X hX h) q

end ECPoints.Curve

#print axioms ECPoints.Curve.ramified_iff
#print axioms ECPoints.Curve.generated_test
#print axioms ECPoints.Curve.two_prime_test
