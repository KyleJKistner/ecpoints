import Bridge.HaarFiniteJetArrayTest
import Bridge.HaarFiniteJetPrior
import Bridge.HaarFiniteJetHermitian

/-!
# Performing the comparison over the genuine prior ring

At step q, the coefficient variables are indexed by earlier successes
only. The old variables appearing in the group-ring readout and in the
prescribed Frobenius target are fixed by inclusion after deletion.
The smaller comparison therefore proves the full jet pattern.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open Selmer Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt Matrix
open scoped Classical Fin.CommRing

variable {p : Nat.Primes} {k j l d : ℕ} {Γ I : Type}
  (place : Fin j × Fin l ↪ I) (P : Finset (Fin j × Fin l))
  (q : Fin j × Fin l) (V : ResidualMatrix p d)

theorem jetSlot_kept (p : Nat.Primes) (i : I) :
    Kept P (jetSlot p place P q i).fst ∧ Kept P (jetSlot p place P q i).snd := by
  by_cases hi : i ∈ Set.range place
  · obtain ⟨y, rfl⟩ := hi
    rw [jetSlot_apply, jetVariable]
    split
    · exact ⟨kept_zero P, by change Kept P 1; rw [Kept, map_one, map_one]⟩
    · refine ⟨?_, kept_zero P⟩
      change Kept P (oldVariable (ZMod p.val) (j - 1) P y)
      rw [oldVariable]
      split
      · next hy => exact prior_kept _ _ _ _ hy
      · exact kept_zero P
  · rw [jetSlot_unused place P q i hi]
    exact ⟨kept_zero P, kept_zero P⟩

theorem jetTarget_kept (hq : q ∉ P) (a b : Fin d) :
    Kept P (jetTarget P q V a b) := by
  rw [jetTarget_eq P q hq]
  split
  · next hs =>
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    exact Kept.mul P (kept_product P _ hs) (kept_scalar P _)
  · exact kept_zero P

variable [Group Γ] (ψ : I → Additive Γ →+ Fin (p.val ^ (k + 1)))
    (r : Fin j × Fin l → ℕ)

abbrev OldRing (p : Nat.Primes) {j l : ℕ} (r : Fin j × Fin l → ℕ) (q : Fin j × Fin l) :=
  Prior (ZMod p.val) (j - 1) (earlier r q)

def oldArrayTest : JetTest (ZMod p.val) (OldRing p r q) (Fin d)
    (SwitchRing.Frame.Arithmetic.ν ψ) :=
  priorTest (earlier r q) (arrayTest ψ place r q V)

theorem oldArrayTest_hermitian (hV : Shape j V) :
    letI := signedStar (ZMod p.val) (↥(earlier r q)) (j - 1)
    (oldArrayTest place q V ψ r).Zᴴ = (oldArrayTest place q V ψ r).Z :=
  priorTest_hermitian (earlier r q) (arrayTest ψ place r q V)
    (jetTarget_hermitian (earlier r q) q (earlier_fresh r q) hV)

theorem oldArrayTest_variable (y : ↥(earlier r q)) :
    ((oldArrayTest place q V ψ r).t (place y.val)).fst =
      variableAt (ZMod p.val) (↥(earlier r q)) (j - 1) y := by
  change priorProjection (ZMod p.val) (j - 1) (earlier r q)
    (jetSlot p place (earlier r q) q (place y.val)).fst = _
  have hne : y.val ≠ q := fun h => earlier_fresh r q
    (Eq.mp (congrArg (fun z => z ∈ earlier r q) h) y.2)
  rw [jetSlot_apply, jetVariable, ite_eq_right hne, algebraMap_eq_inl, fst_inl,
    oldVariable, ite_eq_left y.2, priorProjection_variable, priorVariable, dite_eq_left y.2]

variable {R : Type} [CommRing R] [Fintype I] [DecidableEq I]
  (ρ : R →+* ZMod p.val)
  (A : Matrix (Fin d) (Fin d) (GroupRing R (Selmer.SwitchRing.Switches I (p.val ^ (k + 1)))))

theorem jetPattern_of_oldArrayTest
    (h : ∀ a, (oldArrayTest place a V ψ r).Holds ρ A) :
    JetPattern ρ A place r V := by
  intro a
  exact holds_of_prior (earlier r a) (arrayTest ψ place r a V)
    (jetSlot_kept place _ a p) (jetTarget_kept _ a V (earlier_fresh r a)) (h a)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.oldArrayTest
#print axioms ECPoints.Conductor.HaarFinite.oldArrayTest_hermitian
#print axioms ECPoints.Conductor.HaarFinite.oldArrayTest_variable
#print axioms ECPoints.Conductor.HaarFinite.jetPattern_of_oldArrayTest
