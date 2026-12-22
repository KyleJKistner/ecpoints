import Bridge.HaarFiniteMarkedLimit
import Bridge.PowerLocalSplitSupport

/-!
# The outside-ramification height and the full conductor sample
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7900

namespace ECPoints.Conductor.HaarFinite.Outside
open ECPoints.Statement ECPoints.PowerLocal Tame
open OAI.NumberTheory.RankCircuits.XL North
open Function Filter
open scoped Classical Topology

variable {G : Type} [CommGroup G] [Fintype G] {X : ℝ}
  (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

/-- The finite primes omitted from the norm are p and the given T. -/
def primes (f : GQ →* G) (lc : IsLocallyConstant f) : PrimeSet :=
  Tame.active p f lc \ T

include hG in
theorem mem_primes (f : GQ →* G) (lc : IsLocallyConstant f) (q : Nat.Primes) :
    q ∈ primes p T f lc ↔ q ∉ ({p} ∪ T : PrimeSet) ∧
      ∃ i ∈ inertia q, f (loc q i) ≠ 1 := by
  rw [primes,Finset.mem_sdiff,Tame.active_iff]
  constructor
  · rintro ⟨⟨hne,hn⟩,ht⟩
    exact ⟨fun he => (Finset.mem_union.mp he).elim
      (fun h => hne (Finset.mem_singleton.mp h)) ht, lift q,lift_mem q,hn⟩
  · rintro ⟨h,i,hi,hn⟩
    have hq : q ≠ p := fun e => h (Finset.mem_union_left _ (Finset.mem_singleton.mpr e))
    refine ⟨⟨hq,fun e => hn ?_⟩,fun e => h (Finset.mem_union_right _ e)⟩
    exact Tame.same_on_inertia p q hq hG (g := 1) lc IsLocallyConstant.one e i hi

/-- Smith II Definition 2.2 over the rationals, in prime order. We
keep the full set of locally constant maps, including the trivial one. -/
def sample (G : Type) [CommGroup G] (X : ℝ) : Set (GQ →* G) :=
  {f | ∃ lc : IsLocallyConstant f, (Split.modulus (primes p T f lc) : ℝ) ≤ X}

omit [Fintype G] in
theorem lc (f : ↥(sample p T G X)) : IsLocallyConstant f.val := f.property.choose

omit [Fintype G] in
theorem bound (f : ↥(sample p T G X)) :
    (Split.modulus (primes p T f.val (lc p T f)) : ℝ) ≤ X :=
  f.property.choose_spec

omit [Fintype G] in
theorem support_le (f : GQ →* G) (hf : IsLocallyConstant f) :
    Split.modulus (primes p T f hf) ≤ Tame.modulus p f hf := by
  apply Nat.le_of_dvd (Tame.modulus_pos _ _ _)
  rw [← Nat.prod_primeFactors_of_squarefree (Split.modulus_squarefree _),
    Split.factors_modulus,Tame.modulus,Tame.indices]
  apply Finset.prod_dvd_prod_of_subset
  intro n hn
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hn
  exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mp hq).1

/-- Every marked character of conductor at most X has outside height
at most X. No scaling by a local conductor factor is required. -/
def embed (X : ℝ) : ↥(MarkedSpace G X) ↪ ↥(sample p T G X) where
  toFun φ := ⟨φ.val.val,(marked_bounded p hp hG φ).1,
    (Nat.cast_le.mpr (support_le p T _ _)).trans
      (Tame.modulus_le p _ _ (marked_bounded p hp hG φ))⟩
  inj' _ _ h := Subtype.ext (Subtype.ext (congrArg (fun v : ↥(sample p T G X) => v.val) h))

#print axioms mem_primes
#print axioms embed

end ECPoints.Conductor.HaarFinite.Outside
