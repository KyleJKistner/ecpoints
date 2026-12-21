import Bridge.PowerBadWindows

/-!
# Removing a fixed prime from an exceptional-field screen

We allow the exponent of the removed prime to vary without a bound.
Only the constant in the discriminant inequality changes.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6000

namespace ECPoints.Exclusion
open Selmer.Support
open scoped Classical
variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good)

def hit (T : ℕ) (m : ℕ) : Prop :=
  ∃ u, F.bad u ∧ T ≤ F.disc u ∧ rad (F.support u) ∣ m

variable (p : Nat.Primes)

theorem erase_bound (s : Finset ℕ) : rad s ≤ p.val * rad (s.erase p.val) := by
  by_cases h : p.val ∈ s
  · unfold rad
    exact (Finset.mul_prod_erase s (fun q => q) h).symm.le
  · rw [Finset.erase_eq_of_notMem h]
    exact Nat.le_mul_of_pos_left _ p.property.pos

def erase : BadFields U good where
  bad := F.bad
  support u := (F.support u).erase p.val
  disc := F.disc
  D := F.D
  B := F.B * p.val ^ F.D
  K := F.K
  start := F.start
  degree_pos := F.degree_pos
  const_pos := Nat.mul_pos F.const_pos (pow_pos p.property.pos _)
  count_nonneg := F.count_nonneg
  primes u hu := (F.primes u hu).subset (Finset.erase_subset _ _)
  discriminant u hu := by
    refine (F.discriminant u hu).trans ?_
    rw [mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (erase_bound p _) _)
  sparse := F.sparse

theorem hit_erase {T m n : ℕ} (h : hit F T (p.val ^ n * m)) : hit (erase F p) T m := by
  obtain ⟨u,hu,hd,hm⟩ := h
  refine ⟨u,hu,hd,?_⟩
  let s := (F.support u).erase p.val
  change rad s ∣ m
  have hs : Admissible good s := (F.primes u hu).subset (Finset.erase_subset _ _)
  have hh : p.val.Coprime (rad s) := by
    refine p.property.coprime_iff_not_dvd.mpr fun hp => ?_
    have mem := (Nat.mem_primeFactors_of_ne_zero hs.pos.ne').mpr ⟨p.property,hp⟩
    unfold rad at mem
    rw [Nat.primeFactors_prod (fun q hq => Nat.prime_iff.mpr (hs q hq).1)] at mem
    exact Finset.notMem_erase _ _ mem
  have hsub : rad s ∣ rad (F.support u) := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  exact (hh.pow_left n).symm.dvd_of_dvd_mul_left (hsub.trans hm)

open Filter

def lower (T : ℝ → ℕ) (Y : ℝ) := sInf (T '' Set.Ici Y)

theorem lower_le (T : ℝ → ℕ) {X Y : ℝ} (h : Y ≤ X) : lower T Y ≤ T X :=
  csInf_le (OrderBot.bddBelow _) ⟨X,h,rfl⟩

theorem lower_top {T : ℝ → ℕ} (ht : Tendsto T atTop atTop) :
    Tendsto (lower T) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  obtain ⟨x,hx⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop k))
  filter_upwards [eventually_ge_atTop x] with y hy
  apply le_csInf ((Set.nonempty_Ici (a := y)).image T)
  rintro _ ⟨z,hz,rfl⟩
  exact hx z (hy.trans hz)

end ECPoints.Exclusion

#print axioms ECPoints.Exclusion.hit_erase
#print axioms ECPoints.Exclusion.lower_top
