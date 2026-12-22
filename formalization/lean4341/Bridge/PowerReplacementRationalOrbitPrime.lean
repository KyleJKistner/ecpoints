import Bridge.PowerReplacementRationalOrbitMode

/-!
# A finite list of ordinary fields for the silent-pivot law

Only the cyclic subgroups of the full projected label space are
needed. The zero direction already contains the progression field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6800
set_option synthInstance.maxHeartbeats 125000

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray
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

open ECPoints.Exclusion.PrimeIdeals ECPoints.Curve.Record
open Module NumberField IntermediateField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (k n : ℕ) (B : PrimeSet) (hk : k ≤ n)
    (S : PrimeSet) (covers : ∀ q, MarkedData.bad E p q → q ∈ S)
    {t ε : ℝ} (ht : 0 ≤ t)

local notation "F₀" => cut (ECPoints.Curve.Record.level p n)
local notation "B₀" => Real.sqrt t + Finset.card (S ∪ B)
local notation "E₀" => 2 * ((p.val : ℝ)+1) * (ε + (B₀))


def Silent (t ε : ℝ) : Prop :=
  ∀ c : Directions p k B, ThreeIdeals E p k n B hk (exps p k B c) t ε

theorem at_zero (M : IntermediateField ℚ QB) :
    Mode.field p (k+1) B (exps p k B (index p k B 0)) M = M := by
  rw [same_field (index_exps p k B (index p k B 0))]
  simp only [Mode.field,withRoot,Mode.radical,Pi.zero_apply,pow_zero,Finset.prod_const_one]
  rw [sup_eq_left]
  exact adjoin_simple_le_iff.mpr (one_mem _)

theorem progression (h : Silent E p k n B hk t ε) :
    let _ := progress_number p n
    IdealError (F₀) t ε := by
  let _ := progress_number p n
  let c := index p k B 0
  let _ := radical_number p k n B (exps p k B c)
  have hh : IdealError (Mode.field p (k+1) B (exps p k B c) (F₀)) t ε := (h c).2.1
  have eq {M J : IntermediateField ℚ QB} [NumberField M] [NumberField J]
      (e : M = J) : IdealError M t ε → IdealError J t ε := by
    subst M
    exact id
  exact eq (at_zero p k B (F₀)) hh

include covers ht in
theorem clean_mode (u : Nat.Primes → ℕ) (h : ThreeIdeals E p k n B hk u t ε) :
    ModeError E p k n B hk u t (E₀) := by
  let _ := mode_number E p k n B u
  let _ := mode_galois E p k n B hk u
  let _ := radical_number p k n B u
  let M := Mode.field p (k+1) B u (Kummer.linearField E p n)
  let _ : Normal ℚ M := (mode_galois E p k n B hk u).2
  have hs : Discriminant.radical (S ∪ B) M ∣ 1 := by
    apply Discriminant.radical_dvd
    intro q hq _
    obtain ⟨h₁,h₂⟩ := not_or.mp (mt Finset.mem_union.mpr hq)
    obtain ⟨ne,hg⟩ := covers_good E p (fun a => h₁ (covers q a))
    exact mode_unram E p k n B u ne hg h₂
  obtain ⟨hm,hr,i,hi⟩ := h
  have he := quiet_error M (S ∪ B) Nat.one_pos (X := 1) (by norm_num) hs ht _
    (event_stable E p k n B hk u) p (rootKernel E p k n B u)
    (rootKernel_order E p k n B u) (event_iff_power E p k n B hk u) i
    ((fixed_test _ (fixed_bot M)).mpr hm) hi
    ((fixed_test _ (fixed_root E p k n B u)).mpr hr)
  rw [Real.log_one,zero_div,add_zero] at he
  exact he

include covers ht in
theorem progression_error (h : Silent E p k n B hk t ε) :
    ProgressError p n t (E₀) := by
  let _ := progress_number p n
  let _ := (cut_galois _ (level_lc p n)).2
  have hs : Discriminant.radical (S ∪ B) (F₀) ∣ 1 := by
    apply Discriminant.radical_dvd
    intro q hq _
    have ne : q ≠ p := fun he => hq (Finset.mem_union_left _ (covers q (.inl he)))
    exact (unram_iff_ker _ (level_lc p n) q).mpr (fun g hg => level_unram p q n ne hg)
  have he := ECPoints.Exclusion.Sparse.ideal_to_identity (F₀) (S ∪ B)
    Nat.one_pos (X := 1) (by norm_num) hs ht (progression E p k n B hk h)
  rw [Real.log_one,zero_div,add_zero] at he
  have nn := (abs_nonneg _).trans he
  exact he.trans (le_mul_of_one_le_left nn (by linarith [Nat.cast_nonneg (α:=ℝ) p.val]))

include covers ht in
theorem silent_prime {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    (H : InertiaType ℓ C n k)
    (pos : ∀ v ∈ B, 0 < MarkedData.width E p v)
    (away : ∀ v ∈ B, v ∉ S) (odd : 3 ≤ p.val)
    (h : Silent E p k n B hk t ε) :
    PrimeAt E p k ℓ S C B n (primeMass t) (cost p n * ((E₀) + S.card)) t := by
  refine prime_at E p k ℓ S n B H hk pos odd ⟨progress_error p n S ht
    (covers p (.inl rfl)) (progression_error E p k n B hk S covers ht h),?_⟩
  intro u
  let c := index p k B u
  have e : index p k B u = index p k B (exps p k B c) := (index_exps p k B c).symm
  rw [same_primes e,same_size e]
  exact mode_error E p k n B hk (exps p k B c) S covers pos away odd ht
    (clean_mode E p k n B hk S covers ht _ (h c))

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.Silent
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.at_zero
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.progression
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.clean_mode
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.progression_error
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.Ray.silent_prime
