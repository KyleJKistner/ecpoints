import Bridge.HaarFiniteCoordinates
import Bridge.HaarFiniteElementaryTransfer

/-!
# Finite search targets

A target consists of a positive order below the precision, together with
one upper-triangular coordinate. A diagonal coordinate is allowed exactly
in odd degree. The order and coordinate specify the residue matrix.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open ECPoints.Statement
open scoped Classical

variable {p : Nat.Primes} {k d m j l : ℕ} {B : Type*}

/-- The indices of all elementary targets, independent of the switch sample. -/
abbrev Target (d m : ℕ) := {t : Fin m × Fin d × Fin d //
  0 < t.1.val ∧ (t.2.1 < t.2.2 ∨ (t.2.1 = t.2.2 ∧ Odd t.1.val))}

namespace Target

def order (t : Target d m) : ℕ := t.1.1.val

theorem positive (t : Target d m) : 0 < t.order := t.2.1

theorem below (t : Target d m) : t.order < m := t.1.1.isLt

def matrix (t : Target d m) (p : Nat.Primes) : ResidualMatrix p d :=
  if t.1.2.1 = t.1.2.2 then Matrix.single t.1.2.1 t.1.2.1 1
    else pairShape p t.order t.1.2.1 t.1.2.2

theorem shape (t : Target d m) (p : Nat.Primes) : Shape t.order (t.matrix p) := by
  unfold matrix
  split
  · next he => exact diagonal_shape p ((t.2.2.resolve_left (not_lt_of_ge he.ge)).2) _
  · exact pairShape_shape p _ _ _

theorem empty_of_low_precision (hm : m ≤ 1) : IsEmpty (Target d m) :=
  ⟨fun t => (Nat.not_lt_of_ge hm) (Nat.lt_of_le_of_lt t.positive t.below)⟩

theorem empty_of_zero_dimension (m : ℕ) : IsEmpty (Target 0 m) :=
  ⟨fun t => Fin.elim0 t.1.2.1⟩

end Target

/-- Exactly the list of tests required from the finite search. -/
theorem elementaryArrays_iff_targets (code : B → SkewHermMod p k d m) (l : ℕ) :
    ElementaryArrays l code ↔
      ∀ t : Target d m, RealizesShape t.below l code (t.matrix p) := by
  constructor
  · intro h t
    obtain ⟨hpair, hdiag⟩ := h t.order t.positive t.below
    unfold Target.matrix
    split
    · next he => exact hdiag (t.2.2.resolve_left (not_lt_of_ge he.ge)).2 _
    · next he => exact hpair _ _ (t.2.2.resolve_right (fun a => he a.1))
  · intro h j hpos hj
    constructor
    · intro i r hi
      specialize h ⟨(⟨j, hj⟩, i, r), hpos, Or.inl hi⟩
      simpa only [Target.matrix, Target.order, ite_eq_right hi.ne] using h
    · intro ho i
      specialize h ⟨(⟨j, hj⟩, i, i), hpos, Or.inr ⟨rfl, ho⟩⟩
      simpa only [Target.matrix, Target.order, ↓reduceIte] using h

/-- A single expansion and the subarrays located by each target search
suffice. No comparison of the different locating injections is needed. -/
theorem elementaryArrays_of_target_embeddings {I A : Type} [Fintype I] [Fintype A]
    (l : ℕ) (code : (I → Bool) → SkewHermMod p k d m)
    (C : A → Matrix (Fin d) (Fin d) (Coeff p k m)) (n : A → I → ℕ)
    (he : ∀ b, quotientEmbedding p k d m (code b) = switchEvaluation (finitePi p k m) C n b)
    (hs : ∀ t : Target d m, SupportsShape t.order l
      (fun a => (C a).map (finiteResidue p k (Nat.zero_lt_of_lt t.below))) n (t.matrix p)) :
    ElementaryArrays l code := by
  apply (elementaryArrays_iff_targets code l).mpr
  intro t
  obtain ⟨u, hu⟩ := hs t
  exact realizesShape_of_embedding t.below code C n he u _ hu

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.Target.shape
#print axioms ECPoints.Conductor.HaarFinite.Target.empty_of_low_precision
#print axioms ECPoints.Conductor.HaarFinite.Target.empty_of_zero_dimension
#print axioms ECPoints.Conductor.HaarFinite.elementaryArrays_iff_targets
#print axioms ECPoints.Conductor.HaarFinite.elementaryArrays_of_target_embeddings
