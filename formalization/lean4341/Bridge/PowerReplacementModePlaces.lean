import Bridge.PowerReplacementModeClass
import Bridge.PowerReplacementModeCentered

/-!
# Removing ramified primes at the level of the exact sets

The fixed exclusion includes the coefficient prime and all bad places.
A label place has positive width, so it never appears in the silent
count. This gives literal equalities outside the fixed exclusion.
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
open Module IntermediateField
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k n : ℕ) (B : PrimeSet) (hk : k ≤ n) (u : Nat.Primes → ℕ)
local notation "χ₀" => Mode.character p (k+1) B u n (Nat.succ_le_succ hk)
local notation "L₀" => Kummer.linearField E p n
local notation "M₀" => Mode.field p (k+1) B u (Kummer.linearField E p n)
local notation "Γ₀" => LinearImage E p n
local notation "Π₀" => (modePair E p k n B hk u)

open NumberField
variable (S : PrimeSet)
    (covers : ∀ q, MarkedData.bad E p q → q ∈ S)
    (pos : ∀ v ∈ B, 0 < MarkedData.width E p v)

omit [E.IsElliptic] in
theorem covers_good {q : Nat.Primes} (hne : ¬MarkedData.bad E p q) :
    q ≠ p ∧ Ramification.Good E q :=
  ⟨fun e => hne (.inl e),by_contra fun h => hne (.inr h)⟩

theorem mode_number : NumberField (M₀) := by
  let _ : FiniteDimensional ℚ (L₀) := (cut_galois _ (joint_lc E p _ (level_lc p n))).1
  let _ := Mode.finite p (k+1) B u (L₀)
  exact NumberField.of_module_finite ℚ _

theorem linear_unram [NumberField (Kummer.linearField E p n)]
    {q : Nat.Primes} (ne : q ≠ p) (good : Ramification.Good E q) :
    Unram (L₀) q := by
  apply (unram_iff_ker _ (joint_lc E p _ (level_lc p n)) q).mpr
  intro g hg
  exact Prod.ext (Units.ext (residual_unram E p q ne good hg)) (level_unram p q n ne hg)

theorem mode_unram [NumberField (Mode.field p (k+1) B u (Kummer.linearField E p n))]
    {q : Nat.Primes} (ne : q ≠ p) (good : Ramification.Good E q) (away : q ∉ B) :
    Unram (M₀) q := by
  let _ : NumberField (L₀) := (ECPoints.PowerLocal.Replacement.Split.lower_galois E p n).1
  exact Mode.unram p (k+1) B u (L₀) q ne away (linear_unram E p n ne good)

include covers pos in
theorem mode_places [Normal ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))]
    [IsGalois ℚ (Mode.field p (k+1) B u (Kummer.linearField E p n))]
    [NumberField (Mode.field p (k+1) B u (Kummer.linearField E p n))]
    {q : Nat.Primes} {t : ℝ} (ht : 0 ≤ t) :
    q ∈ modePrimes E p k S n B u 1 t ↔
      (q.val : ℝ) ≤ t ∧ q ∉ S ∧ Unram (M₀) q ∧ modeEvent E p k n B hk u (atPrime (M₀) q) := by
  rw [modePrimes,Finset.mem_filter,quiet,Finset.mem_filter,mem_primes p S n ht,pow_one]
  constructor
  · rintro ⟨⟨⟨hl,hs,hd⟩,hw⟩,hm⟩
    obtain ⟨ne,hg⟩ := covers_good E p (fun h => hs (covers q h))
    exact ⟨hl,hs,mode_unram E p k n B u ne hg (fun h => (pos q h).ne hw.symm),
      (event_prime E p k n B hk u ne).mpr ⟨hw,hd,hm⟩⟩
  · rintro ⟨hl,hs,_,he⟩
    have ne : q ≠ p := fun eq => hs (covers q (.inl eq))
    obtain ⟨hw,hd,hm⟩ := (event_prime E p k n B hk u ne).mp he
    exact ⟨⟨⟨hl,hs,hd⟩,hw⟩,hm⟩

local notation "F₀" => cut (level p n)

theorem progress_number : NumberField (F₀) := by
  let _ := (cut_galois _ (level_lc p n)).1
  exact NumberField.of_module_finite ℚ _

theorem progress_stable : Stable (fun z : Gal((F₀)/ℚ) => z = 1) := by
  intro x y
  change y⁻¹ * x * y = 1 ↔ x = 1
  rw [mul_assoc,inv_mul_eq_one]
  constructor
  · intro h
    exact mul_right_cancel (h.symm.trans (one_mul y).symm)
  · exact fun h => by rw [h,one_mul]

theorem progress_main [IsGalois ℚ (cut (level p n))] (μ : ℝ) :
    μ * portionOf (fun z : Gal((F₀)/ℚ) => z = 1) = μ / Nat.totient (p.val ^ (n+1)) := by
  let _ := (cut_galois _ (level_lc p n)).1
  rw [portionOf,IsGalois.card_aut_eq_finrank,Record.level_degree,
    Nat.totient_prime_pow_succ p.property]
  simp [div_eq_mul_inv]

theorem progress_places [IsGalois ℚ (cut (level p n))] [NumberField (cut (level p n))]
    (hp : p ∈ S) {q : Nat.Primes} {t : ℝ} (ht : 0 ≤ t) :
    q ∈ primes p S n t ↔
      (q.val : ℝ) ≤ t ∧ q ∉ S ∧ Unram (F₀) q ∧ atPrime (F₀) q = 1 := by
  rw [mem_primes p S n ht]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro hs
  have ne : q ≠ p := fun h => hs (h.symm ▸ hp)
  have hu := (unram_iff_ker _ (level_lc p n) q).mpr (fun g hg => level_unram p q n ne hg)
  rw [and_iff_right hu,← level_frob p n ne,← MonoidHom.mem_ker,← cut_fixing _ (level_lc p n),
    ← IntermediateField.restrictNormalHom_ker,MonoidHom.mem_ker]
  rfl

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.mode_unram
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.mode_places
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.progress_main
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.progress_places
