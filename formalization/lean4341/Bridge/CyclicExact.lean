import Bridge.CyclicCompatibility
import Bridge.CyclotomicSplitting

/-!
# Exactness on the restricted Galois group

Take a number field, an odd prime, and a finite support containing all
places over that prime. Every supported absolute scalar Tate H² class
descends. Thus the image of restricted localization is the hyperplane
of tuples whose invariants sum to zero. Descent need not be unique.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200
namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local
open Procyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization
open Function Filter Topology

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  (S : Set (FinPlace K)) (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)

theorem restricted_descent (odd : 2 < p) (hs : S.Finite)
    (u : (absoluteConditions K p).H2) (hu : Supported S u) :
    ∃ w, inflate S away w = u := by
  obtain ⟨z,rfl⟩ := (absoluteConditions K p).cls_surjective u
  obtain ⟨L,hL,hKL,unram,b,hb,db⟩ := splitting_layer z odd hs away hu
  obtain ⟨t⟩ := choose_outside S z hu
  obtain ⟨c,A⟩ := adjust hKL t away hb db
  exact descend_open S hKL away unram z A.lc A.left (A.compatible away unram)

variable [Fintype S]

theorem restricted_exact (odd : 2 < p) (b : S → ZMod p) :
    (∃ w : (quotientConditions S away).H2,
      ∀ v, coordinate S away odd v (tateLocalization S away w v) = b v) ↔
      ∑ v, b v = 0 := by
  constructor
  · rintro ⟨w,e⟩
    exact (Finset.sum_congr rfl fun v _ => (e v).symm).trans (global_sum S away odd w)
  exact (descent_iff S away odd).mp
    (restricted_descent S away odd (Set.toFinite S)) b

/-- The local class version, directly in terms of the archive's
localization map and the normalized scalar invariants. -/
theorem localization_iff (odd : 2 < p) (w : ∀ v, (localConditions S away v).H2) :
    w ∈ LinearMap.range (tateLocalization S away) ↔
      ∑ v, coordinate S away odd v (w v) = 0 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact global_sum S away odd u
  intro h
  obtain ⟨u,hu⟩ := (restricted_exact S away odd _).mpr h
  exact ⟨u,funext fun v => (coordinate S away odd v).injective (hu v)⟩

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.restricted_descent
#print axioms ECPoints.Global.Cyclic.restricted_exact
#print axioms ECPoints.Global.Cyclic.localization_iff
