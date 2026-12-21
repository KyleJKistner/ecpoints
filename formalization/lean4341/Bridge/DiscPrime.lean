import Bridge.DiscContact
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Lower bound for prime-degree discriminants from a single inertia witness

A nontrivial restriction of an inertia element already realizes full
ramification in a Galois extension of prime degree. The lower bound
holds prime by prime, independently of the choice of conductor.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace ECPoints.Discriminant
open OAI.NumberTheory.RankCircuits.XL North
open NumberField Module
open scoped Classical

variable (F : IntermediateField ℚ QB) [NumberField F] [IsGalois ℚ F] (q : Nat.Primes)

def Hits : Prop :=
  ∃ i ∈ inertia q, (loc q i).restrictNormal F ≠ 1

theorem full_inertia (prime : Nat.Prime (finrank ℚ F)) (hit : Hits F q) :
    ∀ σ : Gal(F/ℚ), ∃ i ∈ inertia q, (loc q i).restrictNormal F = σ := by
  let r : GLoc q →* Gal(F/ℚ) := (AlgEquiv.restrictNormalHom F).comp (loc q)
  let : Fact (Nat.card Gal(F/ℚ)).Prime := ⟨by rwa [IsGalois.card_aut_eq_finrank]⟩
  rcases ((inertia q).map r).eq_bot_or_eq_top_of_prime_card with h|h
  · obtain ⟨i,hi,hne⟩ := hit
    have hi' : r i ∈ (inertia q).map r := ⟨i,hi,rfl⟩
    rw [h,Subgroup.mem_bot] at hi'
    exact (hne hi').elim
  · intro σ
    exact show σ ∈ (inertia q).map r by rw [h]; exact Subgroup.mem_top _

def atPrime (prime : Nat.Prime (finrank ℚ F)) (hit : Hits F q) : Total F q where
  v := (via q).comp F.val.toRingHom
  lift σ := by
    obtain ⟨i,hi,rfl⟩ := full_inertia F q prime hit σ
    refine ⟨i,hi,?_⟩
    intro x
    exact (congrArg (via q) ((loc q i).restrictNormal_commutes F x)).trans (via_loc q i x)

/-- Tame contribution at every ramified prime, with a second copy of
the factor at the residue characteristic equal to the degree. -/
theorem prime_dvd (prime : Nat.Prime (finrank ℚ F)) (hit : Hits F q)
    {a : ℕ} (ha : a = 1 ∨ a = 2 ∧ finrank ℚ F = q.val) :
    q.val ^ ((finrank ℚ F - 1) * a) ∣ (discr F).natAbs :=
  Close.dvd (K := F) ((atPrime F q prime hit).distances a ha)

end ECPoints.Discriminant

#print axioms ECPoints.Discriminant.prime_dvd
