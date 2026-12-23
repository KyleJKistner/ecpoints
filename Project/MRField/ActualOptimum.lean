import MRField.MarkedCondition
import MRField.TwistOptimum

/-!
# Optimizing the actual marked local conditions for all subspaces at once

The set of primes and every character are selected after the uniform
height. The list of lattices is finite and independent of both.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.RankCircuits
open scoped Classical
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  (p a : ℕ) [hp : Fact p.Prime]

abbrev Marked := Σ r : Nat.Primes, qbar →+* Qpbar r.val

def groupAt (k : Type) [Field k] [NumberField k] (v : Marked) : Set (SAV.GK k) :=
  region v.2 k

abbrev Candidates (L : ℕ) := Family (pointAction A k) p a L

theorem finite_delta : Finite (D A p a k).ker := by
  rw [← level.one]
  exact finite_level _ _ _ _

instance candidates_finite (L : ℕ) : Finite (Candidates A p a L) := by
  have := finite_delta A p a
  exact finite_choices (D A p a k) _

variable {p a A} {l : ℕ} {φ : SAV.GK k →* Indices p a} {hc : IsLocallyConstant φ}

def suitable (A : AbVar k) (φ : SAV.GK k →* Indices p a) (v : Marked) :=
  Good A p v.1 ∧ ¬ inertiaRegion v.2 k ≤ φ.ker

def balanced (N : Kernel (model A φ hc) (D A p a k) l) (s : Finset Marked) :=
  ∀ H : N.Subspace, ∑ v ∈ s, N.defect H (groupAt k v) p (Coeff.e p a) ≤ 0

variable (A p a)

theorem actual_optimum :
    ∃ L, ∀ (φ : SAV.GK k →* Indices p a) (hc : IsLocallyConstant φ) (s : Finset Marked),
      (∀ v ∈ s, suitable A φ v) →
      ∃ N : Candidates A p a L, balanced (specialize N φ hc) s := by
  have := finite_delta A p a
  obtain ⟨L,h⟩ := twist_optimum (pointAction A k) (delta_surj p a A) (Coeff.e p a)
  refine ⟨L,fun φ hc s hs => ?_⟩
  obtain ⟨N,hN⟩ := h φ hc (total s (groupAt k) p)
  refine ⟨N,?_⟩
  apply best_nonpositive _ _ (delta_surj p a A) hN
  intro v hv
  exact (specialize N φ hc).enough (on_inertia v.2 (hs v hv).1) (hs v hv).2 (contained v.2 k)

end MRField.Ambient
#print axioms MRField.Ambient.actual_optimum
