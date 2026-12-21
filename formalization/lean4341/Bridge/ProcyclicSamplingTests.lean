import Bridge.ProcyclicSamplingProduct

/-!
# Specified sets of effective primes

For two distinct primes the success probabilities multiply. The
same calculation works for every finite subset, even if the retained
width or projected inertia order varies with the tested prime.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical


open Record.Kummer
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n a : ℕ) (ha : a ≤ n+1) (T : Finset Nat.Primes)
    (hp : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hc : common E p n a T = cut (level p n))
    (hg : ∀ q ∈ T, q ≠ p ∧ Ramification.Good E q)
    (σ : Equiv.Perm (Reading p a T)) (j : T → ℕ) (hj : ∀ i, j i ≤ a)

local notation "J₀" => Joint E p n a ha T

def hit (x : J₀) (i : T) : Prop := Effective p a (j i) (observe E p n a ha T σ x i)
def portion (r : ℕ) : ℚ := (p.val : ℚ)^r / (p.val : ℚ)^a

include hp hi hj hc in
theorem subset_hits (U : Finset T) :
    silentChance p a T E n ha (fun x => ∀ i ∈ U, hit E p n a ha T σ j x i) =
      ∏ i ∈ U, portion p a (j i) := by
  let f : T → Option Bool := fun i => if i ∈ U then some true else none
  have he : (fun x => ∀ i ∈ U, hit E p n a ha T σ j x i) = accepts p a T E n ha σ j f := by
    funext x
    apply propext
    apply forall_congr'
    intro i
    by_cases h : i ∈ U <;> simp [f,h,Request,hit]
  rw [he,profile_probability p a T E n ha hp hi σ j hj f hc]
  refine (Finset.prod_subset (Finset.subset_univ U) (f := fun i => chance p a (j i) (f i))
    (fun i _ hi' => by simp [f,hi',chance])).symm.trans ?_
  exact Finset.prod_congr rfl fun i h => by simp [f,h,chance,portion]

include hp hi hj hc in
theorem pair_hits (i l : T) (ne : i ≠ l) :
    silentChance p a T E n ha (fun x => hit E p n a ha T σ j x i ∧ hit E p n a ha T σ j x l) =
      portion p a (j i) * portion p a (j l) := by
  simpa [ne] using subset_hits E p n a ha T hp hi hc σ j hj {i,l}

include hp hi hj hc in
theorem one_hit (i : T) :
    silentChance p a T E n ha (fun x => hit E p n a ha T σ j x i) =
      portion p a (j i) := by
  simpa using subset_hits E p n a ha T hp hi hc σ j hj {i}

include hp hi hj hg in
theorem good_hits (U : Finset T) :
    silentChance p a T E n ha (fun x => ∀ i ∈ U, hit E p n a ha T σ j x i) =
      ∏ i ∈ U, portion p a (j i) :=
  subset_hits E p n a ha T hp hi (common_good E p n a ha T hp hg) σ j hj U

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.subset_hits
#print axioms ECPoints.Curve.Sampling.pair_hits
#print axioms ECPoints.Curve.Sampling.one_hit
#print axioms ECPoints.Curve.Sampling.good_hits
