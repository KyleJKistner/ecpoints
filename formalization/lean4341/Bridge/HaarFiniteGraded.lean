import Bridge.HaarFiniteLeading

/-!
# The successive additive quotients of the finite matrix filtration

The leading coefficient identifies layer j modulo layer j+1 with the
subgroup of residue matrices satisfying the transpose condition, for
1 ≤ j < m and odd residue characteristic.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement
open scoped Classical

variable {p : Nat.Primes} {k d m j : ℕ}

/-- The leading coefficient in the prime field, independent of all lifts. -/
def leadingMatrix (hj : j < m) (x : quotientLayer p k d m j) : ResidualMatrix p d :=
  (exists_leading hj x.1 x.2).choose

theorem leadingMatrix_spec (hj : j < m) (x : quotientLayer p k d m j) :
    Leading hj x.1 (leadingMatrix hj x) :=
  (exists_leading hj x.1 x.2).choose_spec

/-- The additive leading-coefficient map. -/
def leadingHom (p : Nat.Primes) (k d : ℕ) (hj : j < m) :
    quotientLayer p k d m j →+ shapes (ZMod p.val) (Fin d) j :=
  AddMonoidHom.mk' (fun x => ⟨leadingMatrix hj x, (leadingMatrix_spec hj x).shape⟩)
    (fun x y => Subtype.ext ((leadingMatrix_spec hj (x + y)).unique
      ((leadingMatrix_spec hj x).add (leadingMatrix_spec hj y))))

theorem leadingHom_ker (p : Nat.Primes) (k d : ℕ) (hj : j < m) :
    (leadingHom p k d hj).ker =
      (quotientLayer p k d m (j + 1)).addSubgroupOf (quotientLayer p k d m j) := by
  ext x
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, Subtype.ext_iff]
  exact (leadingMatrix_spec hj x).zero_iff

theorem leadingHom_surjective (hp : 3 ≤ p.val) (k d : ℕ) (hpos : 0 < j) (hj : j < m) :
    Function.Surjective (leadingHom p k d hj) := by
  intro A
  obtain ⟨x, hx⟩ := exists_class_of_shape hp k hpos hj A.1 A.2
  exact ⟨⟨x, hx.mem⟩, Subtype.ext ((leadingMatrix_spec hj ⟨x, hx.mem⟩).unique hx)⟩

/-- Layer j modulo the next layer, inside SkewHermMod. -/
abbrev Graded (p : Nat.Primes) (k d m j : ℕ) :=
  quotientLayer p k d m j ⧸
    (quotientLayer p k d m (j + 1)).addSubgroupOf (quotientLayer p k d m j)

/-- The explicit additive isomorphism with the residual shape group. -/
def gradedEquiv (hp : 3 ≤ p.val) (k d : ℕ) (hpos : 0 < j) (hj : j < m) :
    Graded p k d m j ≃+ shapes (ZMod p.val) (Fin d) j :=
  (QuotientAddGroup.quotientAddEquivOfEq (leadingHom_ker p k d hj).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (leadingHom p k d hj)
      (leadingHom_surjective hp k d hpos hj))

@[simp] theorem gradedEquiv_mk (hp : 3 ≤ p.val) (hpos : 0 < j) (hj : j < m)
    (x : quotientLayer p k d m j) :
    (gradedEquiv hp k d hpos hj (QuotientAddGroup.mk x)).1 = leadingMatrix hj x := rfl

/-- In particular a single diagonal coordinate contributes no even-degree
layer at odd primes. -/
theorem graded_one_subsingleton_even (hp : 3 ≤ p.val) (k : ℕ)
    (hpos : 0 < j) (hj : j < m) (he : Even j) :
    Subsingleton (Graded p k 1 m j) := by
  let e := gradedEquiv hp k 1 hpos hj
  have hz (x : Graded p k 1 m j) : e x = 0 := by
    apply Subtype.ext
    ext i r
    rw [Subsingleton.elim r i]
    exact Shape.diagonal (e x).2 he (two_ne_zero_of_odd hp) i
  exact ⟨fun x y => e.injective ((hz x).trans (hz y).symm)⟩

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.leadingHom_ker
#print axioms ECPoints.Conductor.HaarFinite.leadingHom_surjective
#print axioms ECPoints.Conductor.HaarFinite.gradedEquiv
#print axioms ECPoints.Conductor.HaarFinite.gradedEquiv_mk
#print axioms ECPoints.Conductor.HaarFinite.graded_one_subsingleton_even
