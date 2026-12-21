import Bridge.PowerLocalBoxSilentLaw

/-!
# The set of positive-width primes with nontrivial projected inertia

Every label at a prime of positive width stays unchanged on the silent
fiber. In particular the candidate primes, their projected subgroups,
and their orders are all fixed before drawing the remaining pair.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6500
namespace ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y X : ℝ}
  {H : Type*} [Group H] (w : Nat.Primes → ℕ) (ℓ : G →* H) (x : Sample G S Y)

def candidates : PrimeSet :=
  (Split.support x).filter (fun q => 0 < w q ∧ ℓ (Split.value x q) ≠ 1)

theorem mem_candidates (q : Nat.Primes) :
    q ∈ candidates w ℓ x ↔ 0 < w q ∧ ℓ (Split.value x q) ≠ 1 := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  exact (Split.value_ne_one_iff x q).mp fun e => h.2 (by rw [e, map_one])

theorem candidate_outside {q : Nat.Primes} (h : q ∈ candidates w ℓ x) : q ∉ S :=
  Split.outside x (Finset.mem_filter.mp h).1

theorem candidates_card_le : (candidates w ℓ x).card ≤ x.1.val.primeFactors.card := by
  apply Finset.card_le_card_of_injOn (fun q : Nat.Primes => q.val)
  · exact fun q hq => (Split.mem_support x q).mp (Finset.mem_filter.mp hq).1
  · exact fun _ _ _ _ h => Subtype.ext h

namespace Silent
variable {w x} {C : Subgroup G} (A : Silent X x w C)

theorem positive_value (y : A.Fiber) {q : Nat.Primes} (hq : 0 < w q) :
    Split.value y.val q = Split.value x q := by
  have h := A.box.value_fixed_test A.base A.first y (fun r => 0 < w r)
    (fun _ hz => (A.pairs_iff.mp hz).2.2.1.not_gt) hq
  rwa [A.base_build] at h

theorem positive_support (y : A.Fiber) {q : Nat.Primes} (hq : 0 < w q) :
    q ∈ Split.support y.val ↔ q ∈ Split.support x := by
  rw [← Split.value_ne_one_iff, ← Split.value_ne_one_iff, A.positive_value y hq]

theorem candidates_fixed (y : A.Fiber) : candidates w ℓ y.val = candidates w ℓ x := by
  ext q
  rw [mem_candidates, mem_candidates]
  exact and_congr_right fun h => by rw [A.positive_value y h]

theorem candidate_value (y : A.Fiber) {q : Nat.Primes} (hq : q ∈ candidates w ℓ x) :
    Split.value y.val q = Split.value x q :=
  A.positive_value y ((mem_candidates w ℓ x q).mp hq).1

theorem pair_outside_candidates (y : A.Fiber) : (A.pair y).1 ∉ candidates w ℓ x :=
  fun h => (A.pair_spec y).2.2.2.1.not_gt ((mem_candidates w ℓ x _).mp h).1

end Silent
end ECPoints.PowerLocal.Box
