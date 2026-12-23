import MRField.SampleLaw
import MRField.Discriminant
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main

/-!
# Critical-line input and effective sampling

The critical-line statement is a theorem of the pinned OAI library.
All analytic estimates with a varying field were kept independent of
its proof. This file connects the statements.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField.Frobenius
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open Prime.PIT Local IntermediateField Finset
open scoped Classical
variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {p : Nat.Primes} {G : Type} [Group G]

variable {M : IntermediateField ℚ ℂ} [NumberField M] {q : GK K →* G}
open Real NumberField OAI.NumberTheory.RankCircuits.PNT ZetaPrime

open CyclicTests
variable [Fintype G] {R : Finset Nat.Primes} {n : ℕ} [NeZero n] {C t u : ℝ}

theorem lines_proof : Lines := by
  intro E _ _ _
  obtain ⟨g,hg,_,he,hz⟩ :=
    OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine E
  exact onLine_of_continuation E hg he hz

def baseEnvelope (K : Type) [Field K] [NumberField K]
    (G : Type) [Fintype G] (n : ℕ) (R : Finset Nat.Primes) (C : ℝ) :=
  (1+(Fintype.card G:ℝ))^n * Fintype.card G * (C+primeCost R) *
    (1 + Fintype.card G * (Module.finrank ℚ K : ℝ) *
      (1 + (OAI.NumberTheory.RankCircuits.rdLog K + primeCost R + R.card * log (Fintype.card G))))

theorem envelope_bound (sur : Function.Surjective q) (h : Corresponds q ⊥ M)
    (a : Avoid M R) (hC : 0 < C) :
    envelope G n M R C ≤ baseEnvelope K G n R C := by
  have := primeCost_nonneg R
  exact mul_le_mul_of_nonneg_left (scale_degree sur h a) (by positivity)

def constant : ℝ := uniform_theta.choose

theorem constant_pos : 0 < constant := uniform_theta.choose_spec.1

theorem effective [IsTotallyComplex K]
    (hq : IsLocallyConstant q) (sur : Function.Surjective q)
    (hM : Corresponds q ⊥ M) (a : Avoid M R)
    {Y δ : ℝ} (hy : 0 < Y) (hl : 1 ≤ log Y) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hn : ∀ g : G, g^n = 1)
    (hs : 4 * baseEnvelope K G n R constant * exp (-log Y/8) ≤ δ^2)
    (f : G → ℝ) (hf : ∀ g, 0 ≤ f g ∧ f g ≤ 1) :
    let Z := sample q n (fun _ => 1) R Y δ
    δ * Y * Fintype.card G / 2 ≤ log Y * Z ∧ 0 < Z ∧
    |sample q n f R Y δ / Z - (∑ g, f g) / Fintype.card G| ≤ 8*δ := by
  exact normalized constant_pos uniform_theta.choose_spec.2 lines_proof
    hq sur hM a hy hl hd hd' hn
    ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (envelope_bound sur hM a constant_pos) (by norm_num))
      (exp_pos _).le).trans hs) f hf

end MRField.Frobenius
#print axioms MRField.Frobenius.lines_proof
#print axioms MRField.Frobenius.effective
