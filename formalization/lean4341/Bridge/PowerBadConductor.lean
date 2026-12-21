import Bridge.PowerBadDyadic
import Bridge.HaarFiniteSampleCuts
import Bridge.HaarFiniteSmallEvents

/-!
# One exceptional event on actual marked conductors

The threshold may be any sequence tending to infinity. The proof
accounts for the wild contribution to the conductor even when it
also occurs in the support of the exceptional field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 6000

namespace ECPoints.Exclusion
open Selmer.Support
open scoped Classical
variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good)

open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology

variable {G : Type} [CommGroup G] [Fintype G] [Nontrivial G]
  (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
  (T : ℝ → ℕ)

def exception (X : ℝ) (φ : MarkedExt G) :=
  hit F (T X) (kwConductor (fixedField φ))

omit [Nontrivial G] in
theorem marked_imp {X : ℝ} (hx : 0 ≤ X) (φ : ↥(MarkedSpace G X))
    (bad : exception F T X φ.val) :
    markedCut p ∅ hp hG (fun Y => hit (erase F p) (lower T Y)) X φ := by
  let y := markedCoordinates p hp hG φ
  have h : kwConductor (fixedField φ.val) = cost y.1 * (reduced ∅ y).1.val := by
    have hh := reduced_conductor ∅ y
    rw [show realize y = _ from realize_marked p hp hG φ] at hh
    simp only [Split.chosen,Finset.filter_empty,Split.modulus,Finset.prod_empty,mul_one] at hh
    exact hh
  have hadj : adjusted ∅ y ≤ X := by
    simp only [adjusted,Split.cost,Split.chosen,Finset.filter_empty,Split.modulus,
      Finset.prod_empty,Nat.cast_one,div_one]
    exact div_le_self hx (by exact_mod_cast Nat.succ_le_of_lt (cost_pos y.1))
  unfold exception at bad
  rw [h,cost] at bad
  obtain ⟨u,hu,hT,hu'⟩ := hit_erase F p bad
  exact ⟨u,hu,(lower_le T hadj).trans hT,hu'⟩

include hp hG in
theorem rare_marked (ht : Tendsto T atTop atTop) :
    rare (fun X (φ : ↥(MarkedSpace G X)) => exception F T X φ.val) := by
  let _ : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    let : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  let P := markedCut p ∅ hp hG (fun Y => hit (erase F p) (lower T Y))
  have hm : rare P := marked_cut p ∅ hp hG (fun Y => hit (erase F p) (lower T Y))
    (single (erase F p) G ({p} ∪ ∅) (lower T) (lower_top ht))
  apply rare.weaken (Ω := fun X => ↥(MarkedSpace G X)) (P := P) hm
  exact (eventually_ge_atTop 0).mono fun X hx => marked_imp F p hp hG T hx

include hp hG in
theorem marked (ht : Tendsto T atTop atTop) :
    Tendsto (fun X => uniformProb (MarkedSpace G X) (exception F T X)) atTop (𝓝 0) :=
  rare_marked F p hp hG T ht

end ECPoints.Exclusion

#print axioms ECPoints.Exclusion.marked_imp
#print axioms ECPoints.Exclusion.marked
