import Bridge.PowerReplacementSparseSubtract
import Bridge.PowerReplacementModeUniform
import Bridge.ProcyclicSamplingSilent

/-!
# The coprime width-zero event uses just two splitting fields

Write R for the cyclotomic field with one radical adjoined, M for R(E[p]).
When the residual image has order prime to p, the event on M says precisely
that Frobenius is trivial on R but nontrivial on M. This remains true if the
radical has smaller than expected order or its field and the linear field meet.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot
open Filter
open scoped Topology Classical
open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Conductor ECPoints.Global.NorthBridge ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame hiding scale scale_top
open ECPoints.Curve OAI.NumberTheory.RankCircuits.XL Reef
open ECPoints.PowerLocal.Box ECPoints.PowerLocal.Replacement
attribute [local instance] isGalois_fixedField

open ECPoints.Curve.Record
open Module NumberField IntermediateField
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k n : ℕ) (B : PrimeSet) (hk : k ≤ n) (u : Nat.Primes → ℕ)
local notation "F₀" => cut (level p n)
local notation "L₀" => Kummer.linearField E p n
local notation "R₀" => Mode.field p (k+1) B u (cut (level p n))
local notation "M₀" => Mode.field p (k+1) B u (Kummer.linearField E p n)
variable (S : PrimeSet) (covers : ∀ q, MarkedData.bad E p q → q ∈ S)
    (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    (hd : ¬ p.val ∣ Nat.card (residual E p).asGroupHom.range)

theorem radical_number : NumberField (R₀) := by
  let _ := progress_number p n
  let _ := Mode.finite p (k+1) B u (F₀)
  exact NumberField.of_module_finite ℚ _

include hk in
theorem radical_galois : IsGalois ℚ (R₀) := by
  let _ := (cut_galois _ (level_lc p n)).2
  exact root_galois _ _ (level_roots p n (k+1) (Nat.succ_le_succ hk))
    (Mode.radical_pow p (k+1) B u) (Mode.radical_ne p (k+1) B u)

theorem radical_le : (R₀) ≤ (M₀) :=
  sup_le_sup (Kummer.linear_le E p n) le_rfl

include covers in
theorem relative_unram [NumberField (Mode.field p (k+1) B u (cut (level p n)))]
    [NumberField (Mode.field p (k+1) B u (Kummer.linearField E p n))]
    (q : Nat.Primes) (hq : q ∉ S) : Unram (R₀) q → Unram (M₀) q := by
  obtain ⟨ne,hg⟩ := covers_good E p fun h => hq (covers q h)
  let _ : NumberField (L₀) := (Split.lower_galois E p n).1
  have e := (unram_iff_fix_conj (L₀) q).mp (linear_unram E p n ne hg)
  rw [unram_iff_fix_conj,unram_iff_fix_conj]
  intro h g hq' a
  exact (fixing_root _ _ _).mpr ⟨e g hq' a,((fixing_root _ _ _).mp (h g hq' a)).2⟩

include odd hi hd in
theorem quiet_not_identity (g : GQ) (h : g ∈ (F₀).fixingSubgroup) :
    Sampling.width p (residual E p g) = 0 ↔ g ∉ (L₀).fixingSubgroup := by
  let a : BaseGal p n := ⟨g,h⟩
  have e := quiet_prime_to_p E p n odd hi hd ((special E p n).rangeRestrict a)
  rw [ne_eq,Subtype.ext_iff] at e
  change Sampling.width p (residual E p g) = 0 ↔ ¬ special E p n a = 1 at e
  rw [← MonoidHom.mem_ker,Kummer.special_ker] at e
  exact e

include odd hi hd in
theorem split_difference [Normal ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))]
    (g : GQ) :
    modeEvent E p k n B hk u (AlgEquiv.restrictNormalHom (M₀) g) ↔
      g ∈ (R₀).fixingSubgroup ∧ g ∉ (M₀).fixingSubgroup := by
  rw [event_absolute]
  by_cases h : g ∈ (R₀).fixingSubgroup
  · obtain ⟨hf,hx⟩ := (fixing_root _ _ _).mp h
    rw [and_iff_left h,and_iff_right h,quiet_not_identity E p n odd hi hd g hf]
    erw [fixing_root (L₀) (Mode.radical p (k+1) B u) g,and_iff_left hx]
  · exact iff_of_false (fun e => h e.2) (fun e => h e.1)

include covers odd hi hd in
theorem mode_of_splitting {t r m : ℝ}
    [NumberField (Mode.field p (k+1) B u (cut (level p n)))]
    [IsGalois ℚ (Mode.field p (k+1) B u (cut (level p n)))]
    [NumberField (Mode.field p (k+1) B u (Kummer.linearField E p n))]
    [IsGalois ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))]
    (hr : PrimeError (R₀) (fun z => z = 1) t r)
    (hm : PrimeError (M₀) (fun z => z = 1) t m) :
    ModeError E p k n B hk u t (r + m + S.card) := by
  let _ : Normal ℚ (M₀) := (mode_galois E p k n B hk u).2
  exact ECPoints.Exclusion.Sparse.difference_error (R₀) (M₀) (radical_le E p k n B u)
    (modeEvent E p k n B hk u) (split_difference E p k n B hk u odd hi hd)
    S (relative_unram E p k n B u S covers) hr hm

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.radical_number
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.radical_galois
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.radical_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.relative_unram
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.quiet_not_identity
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.split_difference
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.mode_of_splitting
