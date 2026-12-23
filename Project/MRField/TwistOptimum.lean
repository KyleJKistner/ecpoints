import MRField.MixedAction
import MRField.LocalWeight

/-!
# A fixed finite list of candidates suffices for every twist and score
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 880000
namespace MRField.Isogeny
open MRField Orbit
open scoped Classical
variable {G M : Type} [Group G] [TopologicalSpace G] [AddCommGroup M]
    (ρ : DiscreteAction G M) {p a l : ℕ} [hp : Fact p.Prime]
    {φ : G →* Indices p a} {hc : IsLocallyConstant φ}

theorem finite_choices {ρ : DiscreteAction G M} (D : AddMonoid.End M)
    [Finite D.ker] (l : ℕ) : Finite (Kernel ρ D l) := by
  have := LiftGap.finite_levels D l
  let f (N : Kernel ρ D l) := {x : level D l | x.val ∈ N.C}
  apply Finite.of_injective f
  intro N K e
  have he (x : M) (hx : x ∈ level D l) : x ∈ N.C ↔ x ∈ K.C :=
    Set.ext_iff.mp e ⟨x,hx⟩
  have h : N.C = K.C := by
    ext x
    exact ⟨fun hx => (he x (N.killed hx)).mp hx,fun hx => (he x (K.killed hx)).mpr hx⟩
  cases N
  cases K
  cases h
  rfl

def best {ρ : DiscreteAction G M} {D : AddMonoid.End M}
    (N : Kernel ρ D l) (b : ℕ) (score : (Set G → ℕ) → ℤ) : Prop :=
  ∀ j (K : Kernel ρ D j), score (counts K b) ≤ score (counts N b)

theorem twist_optimum [Finite (delta p a M).ker] (hs : Function.Surjective (delta p a M))
    (b : ℕ) :
    ∃ L, ∀ (ψ : G →* Indices p a) (ht : IsLocallyConstant ψ) (score : (Set G → ℕ) → ℤ),
      ∃ N : Family ρ p a L, best (specialize N ψ ht) b score := by
  obtain ⟨L,h⟩ := optimum b (mix_stable ρ p a) hs
  refine ⟨L,fun ψ ht score => ?_⟩
  let ext (T : Set (G × Indices p a) → ℕ) (U : Set G) := T ((fun g => (g,ψ g)) '' U)
  obtain ⟨N,hm⟩ := h (fun T => score (ext T))
  have he {j : ℕ} (K : Family ρ p a j) :
      counts (specialize K ψ ht) b = ext (counts K b) :=
    funext fun U => specialize_fixed K ψ ht U b
  refine ⟨N,fun j K => ?_⟩
  rw [he,← show counts (specialize (universal K) ψ ht) b = counts K b from rfl,he]
  exact hm _ (universal K)

open Kernel
variable {ρ} {D : AddMonoid.End M} {V : Type}
  {N : Kernel ρ D l} (s : Finset V) (U : V → Set G)

def total (p : ℕ) (f : Set G → ℕ) := ∑ v ∈ s, weight p (f (U v))

theorem best_nonpositive [Finite D.ker] (hs : Function.Surjective D) {b : ℕ}
    (hm : best N b (total s U p)) (he : ∀ v ∈ s, N.Enough (U v) b) (H : N.Subspace) :
    ∑ v ∈ s, N.defect H (U v) p b ≤ 0 := by
  rw [Finset.sum_congr rfl (fun v hv => N.defect_eq H _ hs (he v hv) p),
    Finset.sum_sub_distrib,sub_nonpos]
  exact hm _ (N.extend H)

end MRField.Isogeny
#print axioms MRField.Isogeny.twist_optimum
#print axioms MRField.Isogeny.best_nonpositive
