import MRField.Release.Bridge.KummerCorrection
import MRField.Release.Bridge.ProcyclicCorrection
import OAI.NumberTheory.Transcendence.Arith.Adele.Ideal

/-!
# Removing ramification from a primitive

The correction exists if the idèle quotient outside the support has
exponent prime to p. In particular it exists when p does not divide the
class number, and unconditionally over the rational field, provided the
support contains all places above p.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace ECPoints.Global.Kummer
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.Idele
open Procyclic NumberField

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  {S : Set (FinPlace K)} {s : Set Nat.Primes}

theorem correction_pow {n : ℕ} (clears : clearsPow (places K s) n) (hn : ¬p ∣ n)
    (larger : ∀ v ∉ S, FinPlace.resPrime v ∉ s)
    (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) : Correction S (tateLine K p) :=
  correct_pow clears hn larger away

theorem correction (clears : Clears K s)
    (larger : ∀ v ∉ S, FinPlace.resPrime v ∉ s)
    (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) : Correction S (tateLine K p) :=
  correction_pow clears.clearsPow (Nat.Prime.not_dvd_one Fact.out) larger away

theorem correction_classNumber (hn : ¬p ∣ classNumber K)
    (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) : Correction S (tateLine K p) :=
  correction_pow (clearsPow_classNumber (places K ∅)) hn (fun _ _ => id) away

theorem classNumber_bot : classNumber (⊥ : IntermediateField ℚ ℂ) = 1 := by
  let e := Rat.ringOfIntegersEquiv.symm.trans
    (RingOfIntegers.mapRingEquiv (IntermediateField.botEquiv ℚ ℂ).symm.toRingEquiv)
  exact classNumber_eq_one_iff.mpr (IsPrincipalIdealRing.of_surjective e e.surjective)

theorem correction_bot {S : Set (FinPlace (⊥ : IntermediateField ℚ ℂ))}
    (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p) :
    Correction S (tateLine ⊥ p) :=
  correction_classNumber (by rw [classNumber_bot]; exact Nat.Prime.not_dvd_one Fact.out) away

end ECPoints.Global.Kummer

#print axioms ECPoints.Global.Kummer.correction
#print axioms ECPoints.Global.Kummer.correction_classNumber
#print axioms ECPoints.Global.Kummer.correction_bot
