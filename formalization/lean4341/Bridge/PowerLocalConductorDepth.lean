import Bridge.ConductorCyclotomic

/-!
# Least local cyclotomic depth of an unmarked homomorphism

A witness for a finite upper bound suffices to define the depth. A global
cyclotomic modulus always provides such a witness at its local valuation.
The depth depends only on the kernel on inertia, allowing changes of target
and in particular passage to the image.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4200
namespace ECPoints.PowerLocal.ConductorDepth
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Conductor
open scoped Classical

variable (p : Nat.Primes) {G : Type*} [Group G] (f : GQ →* G)

/-- The character kills the level-n cyclotomic kernel on inertia at p. -/
def AtDepth (n : ℕ) : Prop :=
  ∀ i ∈ inertia p, cyclPowMap p n (loc p i) = 1 → f (loc p i) = 1

theorem atDepth_mono {a b : ℕ} (hab : a ≤ b) (ha : AtDepth p f a) : AtDepth p f b := by
  intro i hi hb
  apply ha i hi
  rw [← cyclPowMap_cast hab (loc p i), hb, map_one]

theorem atDepth_zero_iff :
    AtDepth p f 0 ↔ ∀ i ∈ inertia p, f (loc p i) = 1 := by
  refine ⟨fun h i hi => h i hi ?_, fun h i hi _ => h i hi⟩
  have : Subsingleton (ZMod (p.val ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero _)
  exact Subsingleton.elim _ _

/-- On p-inertia the single p-coordinate determines whether the automorphism
fixes the m-th cyclotomic subfield, including when p does not divide m. -/
theorem loc_mem_fixingSubgroup_iff {m : ℕ} (hm : 0 < m)
    {i : GLoc p} (hi : i ∈ inertia p) :
    loc p i ∈ (Statement.cyclotomicSubfield m).fixingSubgroup ↔
      cyclPowMap p (m.factorization p.val) (loc p i) = 1 := by
  rw [← ker_cyclModMap_eq_fixingSubgroup hm, MonoidHom.mem_ker]
  constructor
  · intro h
    by_cases hp : p.val ∈ m.primeFactors
    · exact congrFun h ⟨p.val, hp⟩
    · have hnd : ¬ p.val ∣ m :=
        fun hd => hp (Nat.mem_primeFactors.mpr ⟨p.property, hd, hm.ne'⟩)
      have : Subsingleton (ZMod (p.val ^ m.factorization p.val)) :=
        ZMod.subsingleton_iff.mpr (by rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero])
      exact Subsingleton.elim _ _
  · intro h
    by_cases hp : p.val ∈ m.primeFactors
    · let q : m.primeFactors := ⟨p.val, hp⟩
      calc
        cyclModMap m (loc p i) =
            cyclModIncl m q (cyclPowMap p (m.factorization p.val) (loc p i)) :=
          cyclModMap_loc_inertia_eq_incl m q hi
        _ = 1 := by rw [h, map_one]
    · exact cyclModMap_loc_inertia_eq_one_of_not_mem m hp hi

theorem atDepth_factorization {m : ℕ} (hm : 0 < m)
    (hfix : (Statement.cyclotomicSubfield m).fixingSubgroup ≤ f.ker) :
    AtDepth p f (m.factorization p.val) := by
  intro i hi h
  exact hfix ((loc_mem_fixingSubgroup_iff p hm hi).mpr h)

variable (upper : ∃ n, AtDepth p f n)

/-- The least cyclotomic depth of f on inertia at p. -/
def depth : ℕ := Nat.find upper

theorem depth_spec : AtDepth p f (depth p f upper) := Nat.find_spec upper

theorem depth_le_iff {n : ℕ} : depth p f upper ≤ n ↔ AtDepth p f n :=
  ⟨fun h => atDepth_mono p f h (depth_spec p f upper), Nat.find_min' upper⟩

theorem depth_eq_zero_iff :
    depth p f upper = 0 ↔ ∀ i ∈ inertia p, f (loc p i) = 1 := by
  rw [← Nat.le_zero, depth_le_iff, atDepth_zero_iff]

theorem depth_le_factorization {m : ℕ} (hm : 0 < m)
    (hfix : (Statement.cyclotomicSubfield m).fixingSubgroup ≤ f.ker) :
    depth p f upper ≤ m.factorization p.val :=
  (depth_le_iff p f upper).mpr (atDepth_factorization p f hm hfix)

/-- Exactly the local part of the conductor divisibility criterion. -/
theorem pow_depth_dvd_iff {m : ℕ} (hm : 0 < m) :
    p.val ^ depth p f upper ∣ m ↔
      ∀ i ∈ inertia p, loc p i ∈ (Statement.cyclotomicSubfield m).fixingSubgroup →
        f (loc p i) = 1 := by
  rw [p.property.pow_dvd_iff_le_factorization hm.ne', depth_le_iff]
  exact ⟨fun h i hi hg => h i hi ((loc_mem_fixingSubgroup_iff p hm hi).mp hg),
    fun h i hi he => h i hi ((loc_mem_fixingSubgroup_iff p hm hi).mpr he)⟩

theorem pow_depth_dvd {m : ℕ} (hm : 0 < m)
    (hfix : (Statement.cyclotomicSubfield m).fixingSubgroup ≤ f.ker) :
    p.val ^ depth p f upper ∣ m :=
  (p.property.pow_dvd_iff_le_factorization hm.ne').mpr (depth_le_factorization p f upper hm hfix)

/-- Even a change of codomain leaves the depth unchanged if the two kernels
coincide on inertia. -/
theorem depth_eq_of_inertia_ker_eq {H : Type*} [Group H] (f' : GQ →* H)
    (upper' : ∃ n, AtDepth p f' n)
    (h : ∀ i ∈ inertia p, f (loc p i) = 1 ↔ f' (loc p i) = 1) :
    depth p f upper = depth p f' upper' := by
  apply Nat.le_antisymm
  · exact (depth_le_iff p f upper).mpr fun i hi he =>
      (h i hi).mpr (depth_spec p f' upper' i hi he)
  · exact (depth_le_iff p f' upper').mpr fun i hi he =>
      (h i hi).mp (depth_spec p f upper i hi he)

theorem depth_eq_of_inertia_eq (f' : GQ →* G) (upper' : ∃ n, AtDepth p f' n)
    (h : ∀ i ∈ inertia p, f (loc p i) = f' (loc p i)) :
    depth p f upper = depth p f' upper' :=
  depth_eq_of_inertia_ker_eq p f upper f' upper' fun i hi => by rw [h i hi]

end ECPoints.PowerLocal.ConductorDepth
