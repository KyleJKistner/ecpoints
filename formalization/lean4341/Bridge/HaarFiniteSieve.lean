import Bridge.HaarFiniteKW
import Bridge.HaarFiniteMarked
import Bridge.ConductorMarkedMaps

/-!
# The marked conductor sieve for odd abelian p-groups

Apply the two cyclotomic coordinate maps to the actual marked sample.
This supplies ConductorSieveHyp with no extra arithmetic assumptions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8600

namespace ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Statement
open scoped Classical
attribute [local instance] isGalois_fixedField

variable (G : Type) [CommGroup G] [Fintype G]

theorem full_generates {S : PrimeSet} {X : ℝ} (x : Sample G S X) (hx : Full x) :
    TameSampleGenerates G x := by
  unfold TameSampleGenerates
  apply eq_top_iff.mpr
  intro g _
  by_cases h : g = 1
  · rw [h]
    exact Subgroup.one_mem _
  by_contra hm
  apply hx g h
  intro q he
  apply hm
  have hm' : (x.2 q).val ∈
      Subgroup.closure (Set.range fun i : ↥x.1.val.primeFactors => (x.2 i).val) :=
    Subgroup.subset_closure ⟨q,rfl⟩
  exact Subgroup.zpowers_le.mpr hm' he

def includeFull (S : PrimeSet) (X : ℝ) :
    {x : Sample G S X // Full x} ↪ {x : TameSample G S X // TameSampleGenerates G x} where
  toFun x := ⟨x.val,full_generates G x.val x.property⟩
  inj' := by
    intro x y h
    have he := congrArg Subtype.val h
    exact Subtype.ext he

def lower (S : PrimeSet) (X : ℝ) :
    {x : Sample G S X // Full x} ↪ ↥(MarkedSpace G X) where
  toFun x := ⟨tameSampleToMarked G x.val (full_generates G x.val x.property),
    tameSampleToMarked_mem_markedSpace G x.val (full_generates G x.val x.property)⟩
  inj' := by
    intro x y h
    apply (includeFull G S X).injective
    apply tameSampleToMarked_injective G
    exact congrArg Subtype.val h

def comparison (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G) {S : PrimeSet} (hS : wildPrimes G ⊆ S) : Comparison G S (ExtraChoices G S) where
  lower := lower G S
  upper X := ⟨markedToExtraSample G (Patching.marked_kw p hp hG) hS,
    markedToExtraSample_injective G (Patching.marked_kw p hp hG) hS⟩
  inertia_mem X φ q := by
    have hi := markedToExtraSample_inertiaImage_of_mem G (Patching.marked_kw p hp hG) hS φ q
    rw [marked_inertiaImage_eq] at hi
    exact hi.ge (Subgroup.mem_zpowers _)

/-- The marked conductor sieve, for each group occurring in Theorem 7.1. -/
def marked_sieve (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    [Nontrivial G] : ConductorSieveHyp G :=
  (comparison G p hp hG (S := wildPrimes G) (Finset.Subset.refl _)).sieve
    (Patching.marked_kw p hp hG)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.comparison
#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_sieve
