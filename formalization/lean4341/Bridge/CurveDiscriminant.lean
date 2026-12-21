import OAI.NumberTheory.ShaFiniteness.Pad.Global
import OAI.NumberTheory.RankCircuits.Place.Wild
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# An explicit absolute-discriminant bound from finite ramification support

For any number field of degree at most D, Galois or otherwise, its absolute
discriminant is at most (D! × product of supported primes)^D. At each finite
place we use the sharper logarithmic local different bound with the norm of
the local ramification index. That index divides D!, so the product formula
pays for all wild primes together.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace ECPoints.Discriminant
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness
open NumberField IntermediateField Module Real

variable (S : Finset Nat.Primes) {D : ℕ}

/-- A common multiple of all integers between 1 and D works in place of D!. -/
theorem local_bound (K : Amb) [NumberField K] (hK : finrank ℚ K ≤ D)
    {N : ℕ} (hN : N ≠ 0) (hd : ∀ a : ℕ, 0 < a → a ≤ D → a ∣ N)
    (p : Nat.Primes) (e : Pad p) :
    localDiff K e ≤ localDiff ⊥ e + (log p.val - log ‖(N : Cp p)‖) := by
  have hb : (⊥ : Amb) ≤ K := bot_le
  have hp : 0 < Ram.rel K ⊥ e := Ram.rel_pos (Ram.stab_anti hb)
  have he : Ram.rel K ⊥ e ≤ D := Ram.rel_bound e hb
    (hK.trans (Nat.le_mul_of_pos_right _ finrank_pos))
  have hn : ‖(N : Cp p)‖ ≤ ‖(Ram.rel K ⊥ e : Cp p)‖ := by
    obtain ⟨a,ha⟩ := hd _ hp he
    rw [ha,Nat.cast_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (natCast_mem (cpInt p) a)
  have hl := log_le_log (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hN)) hn
  rw [← add_sub_assoc]
  exact (Ram.extension_rel (e := e) (Ram.stab_anti hb)).trans (sub_le_sub_left hl _)

theorem rd_bound (K : Amb) [NumberField K] (hK : finrank ℚ K ≤ D)
    {N : ℕ} (hN : N ≠ 0) (hd : ∀ a : ℕ, 0 < a → a ≤ D → a ∣ N)
    (hS : ∀ p ∉ S, Unram K p) :
    rdLog K ≤ log N + ∑ p ∈ S, log p.val := by
  let _ : Pads := pads
  have h₀ : rdLog (↥(⊥ : Amb)) = 0 := by
    rw [Ram.rdLog_equiv (botEquiv ℚ ℂ).toRingEquiv,rdLog,discr_rat]
    simp
  have h := Ram.rdLog_le (K := ⊥) (L := K) S
    (fun p => log p.val - log ‖(N : Cp p)‖)
    (fun p _ => local_bound K hK hN hd p)
    (fun p hp e => by rw [Ram.unram_iff.mp (hS p hp) e,Pads.localDiff_bot])
  rw [h₀,zero_add,Finset.sum_sub_distrib,sub_eq_add_neg,add_comm] at h
  exact h.trans (add_le_add (PadTrace.nat_log_sum hN S) le_rfl)

variable (K : Type) [Field K] [NumberField K]

theorem rd_bound_numberField (hK : finrank ℚ K ≤ D)
    {N : ℕ} (hN : N ≠ 0) (hd : ∀ a : ℕ, 0 < a → a ≤ D → a ∣ N)
    (hS : ∀ p ∉ S, Unram K p) :
    rdLog K ≤ log N + ∑ p ∈ S, log p.val := by
  let σ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let e : K ≃ₐ[ℚ] σ.fieldRange := σ.equivFieldRange
  let _ : FiniteDimensional ℚ σ.fieldRange := e.toLinearEquiv.finiteDimensional
  let _ : NumberField σ.fieldRange := NumberField.of_module_finite ℚ _
  rw [Ram.rdLog_equiv e.toRingEquiv]
  apply rd_bound S σ.fieldRange (e.toLinearEquiv.finrank_eq.symm.le.trans hK) hN hd
  intro p hp
  rw [Unram, ← discr_eq_discr_of_algEquiv K e]
  exact hS p hp

/-- Every prime in S is counted once, including the wild primes. -/
theorem absolute (hK : finrank ℚ K ≤ D) (hS : ∀ p ∉ S, Unram K p) :
    (discr K).natAbs ≤ (D.factorial * ∏ p ∈ S, p.val) ^ D := by
  let R := D.factorial * ∏ p ∈ S, p.val
  have hr : 0 < R := Nat.mul_pos (Nat.factorial_pos D)
    (Finset.prod_pos (fun p _ => p.property.pos))
  have h := rd_bound_numberField S K hK (Nat.factorial_ne_zero D)
    (fun _ h₁ h₂ => Nat.dvd_factorial h₁ h₂) hS
  have hr' : log (R : ℝ) = log D.factorial + ∑ p ∈ S, log p.val := by
    rw [show R = _ from rfl, Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast (Finset.prod_pos (fun p (_ : p ∈ S) => p.property.pos)).ne'),
      Nat.cast_prod, Real.log_prod (fun p _ => Nat.cast_ne_zero.mpr p.property.ne_zero)]
  rw [← hr',rdLog,div_le_iff₀ (by exact_mod_cast (finrank_pos (R := ℚ) (M := K)))] at h
  have h₁ : 0 < ((discr K).natAbs : ℝ) :=
    Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  have h₂ : 0 < ((R ^ D : ℕ) : ℝ) := by positivity
  have hb : ((discr K).natAbs : ℝ) ≤ ((R ^ D : ℕ) : ℝ) := by
    rw [← log_le_log_iff h₁ h₂,Nat.cast_natAbs,Int.cast_abs,Nat.cast_pow,Real.log_pow,mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hK) (log_natCast_nonneg R))
  exact_mod_cast hb

/-- Mathlib's ideal-theoretic unramifiedness is exactly the support
condition used by OpenAI. -/
theorem unram_iff (p : Nat.Primes) :
    Unram K p ↔ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p.val : ℤ)}) :=
  NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K)
    (Nat.prime_iff_prime_int.mp p.property)

theorem absolute_of_unramified (hK : finrank ℚ K ≤ D)
    (hS : ∀ p ∉ S, Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p.val : ℤ)})) :
    (discr K).natAbs ≤ (D.factorial * ∏ p ∈ S, p.val) ^ D :=
  absolute S K hK (fun p hp => (unram_iff K p).mpr (hS p hp))

/-- Distinct ramified rational primes of K outside the fixed set S. -/
def outside : Finset Nat.Primes :=
  ((discr K).natAbs.primeFactors.attach.image
    (fun a => (⟨a.val,Nat.prime_of_mem_primeFactors a.property⟩ : Nat.Primes))).filter
      (fun p => p ∉ S)

def radical := ∏ p ∈ outside S K, p.val

theorem mem_outside (p : Nat.Primes) :
    p ∈ outside S K ↔ p ∉ S ∧ ¬ Unram K p := by
  erw [outside,Finset.mem_filter,Finset.mem_image, Unram,not_not,← Int.dvd_natAbs,
    Int.natCast_dvd_natCast,and_comm]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,_,rfl⟩
    exact Nat.dvd_of_mem_primeFactors a.property
  · intro h
    have hm := Nat.mem_primeFactors.mpr
      ⟨p.property,h,(Int.natAbs_ne_zero.mpr (discr_ne_zero K))⟩
    exact ⟨⟨p.val,hm⟩,Finset.mem_attach _ _,rfl⟩

theorem radical_dvd {P : ℕ} (hs : ∀ p ∉ S, ¬ p.val ∣ P → Unram K p) :
    radical S K ∣ P := by
  have hinj : Set.InjOn (fun p : Nat.Primes => p.val) (outside S K : Set Nat.Primes) :=
    fun _ _ _ _ h => Subtype.ext h
  have h := Finset.prod_image (f := fun a : ℕ => a) hinj
  rw [radical,← h]
  apply Finset.prod_primes_dvd
  · intro a ha
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
    exact Nat.prime_iff.mp p.property
  · intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hs',hn⟩ := (mem_outside S K p).mp hp
    exact of_not_not (fun h => hn (hs p hs' h))

/-- This form isolates all fixed support inside a constant. -/
theorem radical_bound (hK : finrank ℚ K ≤ D) :
    (discr K).natAbs ≤ (D.factorial * ∏ p ∈ S, p.val) ^ D * (radical S K) ^ D := by
  have hd : Disjoint S (outside S K) :=
    Finset.disjoint_left.mpr (fun p hp h => ((mem_outside S K p).mp h).1 hp)
  have h := absolute (S ∪ outside S K) K hK (fun p hp => by
    by_contra hn
    have he : p ∉ S := fun hm => hp (Finset.mem_union_left _ hm)
    exact hp (Finset.mem_union_right _ ((mem_outside S K p).mpr ⟨he,hn⟩)))
  rw [Finset.prod_union hd, ← mul_assoc, mul_pow] at h
  exact h

variable (F : Type) [Field F] [NumberField F]

/-- Both estimates descend to an arbitrary number subfield. -/
theorem subfield (i : K →ₐ[ℚ] F) (hF : finrank ℚ F ≤ D) {P : ℕ}
    (hS : ∀ p ∉ S, ¬ p.val ∣ P → Unram F p) :
    radical S K ∣ P ∧
      (discr K).natAbs ≤ (D.factorial * ∏ p ∈ S, p.val) ^ D * (radical S K) ^ D := by
  let _ := i.toAlgebra
  have hd : finrank ℚ K ≤ finrank ℚ F :=
    LinearMap.finrank_le_finrank_of_injective (f := i.toLinearMap) i.injective
  refine ⟨radical_dvd S K ?_,radical_bound S K (hd.trans hF)⟩
  intro p hp hn h
  exact hS p hp hn (dvd_trans h (discr_dvd_discr K F))

theorem support_bound (hK : finrank ℚ K ≤ D) {P : ℕ} (hp : 0 < P)
    (hs : ∀ p ∉ S, ¬ p.val ∣ P → Unram K p) :
    (discr K).natAbs ≤ (D.factorial * ∏ p ∈ S, p.val) ^ D * P ^ D := by
  exact (radical_bound S K hK).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_dvd hp (radical_dvd S K hs)) _))


end ECPoints.Discriminant
#print axioms ECPoints.Discriminant.absolute_of_unramified
#print axioms ECPoints.Discriminant.subfield
#print axioms ECPoints.Discriminant.support_bound
