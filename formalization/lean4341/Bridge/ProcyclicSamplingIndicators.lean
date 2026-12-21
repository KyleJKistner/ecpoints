import Bridge.ProcyclicSamplingUniform
import Bridge.ProcyclicSamplingConditional

/-!
# The individual and paired tests on every feasible retained fibre

The finite law is the uniform counting law on the selected subgroup
event. Its randomness may include arbitrary constraints at primes of bad
reduction and p, and the retained event can condition on any width.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600

namespace ECPoints.Curve.Sampling
open Selmer Selmer.FibreSubgroup OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record
open scoped Topology Classical


open Record.Kummer Moments
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n a : ℕ) (ha : a ≤ n+1) (T U : Finset Nat.Primes) (hUT : U ⊆ T)
    (hg : ∀ q ∈ U, q ≠ p ∧ Ramification.Good E q)
    (P : Joint E p n a ha T → Prop) (hP : Outside E p n a ha T U P)
    (pos : ∃ g, P g)
    (σ : Equiv.Perm (Reading p a U)) (j : U → ℕ) (hj : ∀ i, j i ≤ a)

local notation "J₀" => Joint E p n a ha T
local notation "read₀" => readPart E p n a ha T U hUT

def trialHit (i : U) (g : J₀) := Effective p a (j i) (σ ((read₀) g) i)
def trialRate (i : U) := portion p a (j i)

local notation "H₀" => trialHit E p n a ha T U hUT σ j
local notation "r₀" => trialRate p a U j

include hg hP pos hj

theorem partial_selected (I : Finset U) :
    conditioned E p n a ha T P (fun g => ∀ i ∈ I, (H₀) i g) = ∏ i ∈ I, (r₀) i := by
  let f : U → Option Bool := fun i => if i ∈ I then some true else none
  have he : (fun g => ∀ i ∈ I, (H₀) i g) = partAccepts E p n a ha T U hUT σ j f := by
    funext g
    apply propext
    apply forall_congr'
    intro i
    by_cases h : i ∈ I <;> simp [f,h,Request,trialHit]
  rw [he,partial_profile_probability E p n a ha T U hUT hg P hP pos σ j hj f]
  refine (Finset.prod_subset (Finset.subset_univ I) (f := fun i => chance p a (j i) (f i))
    (fun i _ hi' => by simp [f,hi',chance])).symm.trans ?_
  exact Finset.prod_congr rfl fun i h => by simp [f,h,chance,portion,trialRate]

theorem partial_single (i : U) :
    conditioned E p n a ha T P ((H₀) i) = (r₀) i := by
  simpa using partial_selected E p n a ha T U hUT hg P hP pos σ j hj {i}

theorem partial_double (i l : U) (ne : i ≠ l) :
    conditioned E p n a ha T P (fun g => (H₀) i g ∧ (H₀) l g) = (r₀) i * (r₀) l := by
  simpa [ne] using partial_selected E p n a ha T U hUT hg P hP pos σ j hj {i,l}

local instance jointFintype : Fintype (Joint E p n a ha T) := Fintype.ofFinite _

theorem trial_marginals (I : Finset U) :
    Moments.Marginals (uniformOn P) I (H₀) (r₀) := by
  intro i _
  rw [uniform_total P pos,mul_one,uniform_mass]
  exact partial_single E p n a ha T U hUT hg P hP pos σ j hj i

theorem trial_pairs (I : Finset U) :
    Moments.Pairwise (uniformOn P) I (H₀) (r₀) := by
  intro i _ l _ ne
  rw [uniform_total P pos,mul_one,uniform_mass]
  exact partial_double E p n a ha T U hUT hg P hP pos σ j hj i l ne

end ECPoints.Curve.Sampling

#print axioms ECPoints.Curve.Sampling.partial_selected
#print axioms ECPoints.Curve.Sampling.partial_single
#print axioms ECPoints.Curve.Sampling.partial_double
#print axioms ECPoints.Curve.Sampling.trial_marginals
#print axioms ECPoints.Curve.Sampling.trial_pairs
