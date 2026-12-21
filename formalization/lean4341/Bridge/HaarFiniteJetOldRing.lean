import Bridge.HaarFinitePrefixStar
import Bridge.HaarFiniteJetRestrict

/-!
# The old ring on precisely the earlier variables

For a set P of previous successes, the coefficient ring is the truncated
polynomial quotient with variable type P. Inclusion of those variables
and deletion of all others exhibit the ring as a retract of the full
bookkeeping ring. The old signed star commutes with both maps.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.ReadRing

open scoped Classical

variable (K : Type) [CommRing K] {Q : Type} (e : ℕ) (P : Finset Q)

abbrev Prior (K : Type) [CommRing K] {Q : Type} (e : ℕ) (P : Finset Q) :=
  Poly K (↥P) e

def priorVariable (q : Q) : Prior K e P :=
  if h : q ∈ P then variableAt K (↥P) e ⟨q, h⟩ else 0

theorem priorVariable_square (q : Q) :
    priorVariable K e P q * priorVariable K e P q = 0 := by
  unfold priorVariable
  split
  · exact square _ _ _ _
  · exact zero_mul _

theorem priorVariable_high (T : Finset Q) (ht : e < T.card) :
    ∏ q ∈ T, priorVariable K e P q = 0 := by
  by_cases hs : T ⊆ P
  · let inc : (↥T) ↪ (↥P) := ⟨fun i => ⟨i.1, hs i.2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun a : ↥P => a.val) h)⟩
    have hh := high K (↥P) e (T.attach.map inc) (by
      rw [Finset.card_map, Finset.card_attach]
      exact ht)
    rw [Finset.prod_map] at hh
    rw [← Finset.prod_attach T, ← hh]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact dite_eq_left (hs i.2)
  · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp hs
    exact Finset.prod_eq_zero hi (dite_eq_right hn)

def priorProjection : Poly K Q e →ₐ[K] Prior K e P where
  __ := lift (base K (↥P) e) (priorVariable K e P) (priorVariable_square K e P)
    (priorVariable_high K e P)
  commutes' a := lift_base _ _ _ _ a

theorem priorProjection_variable (i : Q) :
    priorProjection K e P (variableAt K Q e i) = priorVariable K e P i :=
  MvPolynomial.eval₂Hom_X' (base K (↥P) e) (priorVariable K e P) i

def priorInclusion : Prior K e P →ₐ[K] Poly K Q e where
  __ := lift (j := e) (base K Q e) (fun i : P => variableAt K Q e i.val)
    (fun i => square _ _ _ i.val) (by
      intro T ht
      have h := high K Q e (T.map (Function.Embedding.subtype (· ∈ P))) (by
        rw [Finset.card_map]
        exact ht)
      rw [Finset.prod_map] at h
      exact h)
  commutes' a := lift_base _ _ _ _ a

theorem priorInclusion_variable (i : P) :
    priorInclusion K e P (variableAt K (↥P) e i) = variableAt K Q e i.val :=
  MvPolynomial.eval₂Hom_X' (base K Q e) (fun i : P => variableAt K Q e i.val) i

theorem prior_split : Function.LeftInverse (priorProjection K e P) (priorInclusion K e P) := by
  intro x
  induction x using induction_on K (↥P) e with
  | constant a =>
    rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | mul a i ha =>
    rw [map_mul, map_mul, ha, priorInclusion_variable, priorProjection_variable,
      priorVariable, dite_eq_left i.2]

theorem prior_kept (i : Q) (hi : i ∈ P) :
    priorInclusion K e P (priorProjection K e P (variableAt K Q e i)) =
      variableAt K Q e i := by
  rw [priorProjection_variable, priorVariable, dite_eq_left hi, priorInclusion_variable]

theorem prior_deleted (i : Q) (hi : i ∉ P) :
    priorProjection K e P (variableAt K Q e i) = 0 := by
  rw [priorProjection_variable, priorVariable, dite_eq_right hi]

theorem priorProjection_star (x : Poly K Q e) :
    letI := signedStar K Q e
    letI := signedStar K (↥P) e
    priorProjection K e P (star x) = star (priorProjection K e P x) := by
  change priorProjection K e P (negateVariables K Q e x) =
    negateVariables K (↥P) e (priorProjection K e P x)
  induction x using induction_on K Q e with
  | constant a =>
    rw [negate_base, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, negate_base]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | mul a i ha =>
    rw [map_mul, negate_variable, map_mul, map_neg, ha, map_mul, map_mul,
      priorProjection_variable, priorVariable]
    split
    · rw [negate_variable]
    · rw [map_zero, neg_zero]

theorem priorInclusion_star (x : Prior K e P) :
    letI := signedStar K Q e
    letI := signedStar K (↥P) e
    priorInclusion K e P (star x) = star (priorInclusion K e P x) := by
  change priorInclusion K e P (negateVariables K (↥P) e x) =
    negateVariables K Q e (priorInclusion K e P x)
  induction x using induction_on K (↥P) e with
  | constant a =>
    rw [negate_base, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, negate_base]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | mul a i ha =>
    rw [map_mul, negate_variable, map_mul, map_neg, ha, map_mul, map_mul,
      priorInclusion_variable, negate_variable]

end ECPoints.Conductor.HaarFinite.ReadRing

#print axioms ECPoints.Conductor.HaarFinite.ReadRing.prior_split
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.prior_kept
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.prior_deleted
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.priorProjection_star
#print axioms ECPoints.Conductor.HaarFinite.ReadRing.priorInclusion_star
