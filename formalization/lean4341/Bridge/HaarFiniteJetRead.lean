import Bridge.HaarFiniteJetStep

/-!
# Reading the finite matrix with one dual-number direction

The map uses exactly the scalar tower of `SwitchRing.frobenius_of_realization`.
The original coefficient ring can be any finite truncation. The formula
only uses the image of each group coefficient in the residue field.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8000

namespace ECPoints.Conductor.HaarFinite

open Selmer.SwitchRing Selmer.Difference ReadRing
open DualNumber TrivSqZeroExt
open scoped Classical

variable {p : Nat.Primes} {k d j l : ℕ} {I : Type}
variable {R : Type} [CommRing R]
local notation "N" => p.val ^ (k + 1)
local notation "Γ" => Selmer.SwitchRing.Switches I (N)

abbrev PrefixRing (p : Nat.Primes) (j l : ℕ) :=
  ReadRing.Poly (ZMod p.val) (Fin j × Fin l) (j - 1)
local notation "C₀" => PrefixRing p j l

theorem prefix_algebraMap (p : Nat.Primes) (j l : ℕ) :
    algebraMap (ZMod p.val) (PrefixRing p j l) =
      ReadRing.base (ZMod p.val) (Fin j × Fin l) (j - 1) := rfl

variable (u : (Fin j × Fin l) ↪ I) (P : Finset (Fin j × Fin l)) (q : (Fin j × Fin l))

/-- Only the earlier selected positions have nonzero constant term.
The new position contributes the single signed dual-number direction. -/
def jetSlot (p : Nat.Primes) (u : (Fin j × Fin l) ↪ I) (P : Finset (Fin j × Fin l)) (q : (Fin j × Fin l)) :
    I → DualNumber (PrefixRing p j l) :=
  Function.extend u (jetVariable (ZMod p.val) (j - 1) P q) (fun _ => 0)

theorem jetSlot_apply (r : (Fin j × Fin l)) :
    jetSlot p u P q (u r) = jetVariable (ZMod p.val) (j - 1) P q r :=
  Function.Injective.extend_apply u.injective _ _ _

theorem jetSlot_unused (i : I) (hi : i ∉ Set.range u) : jetSlot p u P q i = 0 :=
  Function.extend_apply' _ _ _ hi

theorem jetSlot_sq (i : I) : jetSlot p u P q i ^ 2 = 0 := by
  rw [pow_two]
  by_cases hi : i ∈ Set.range u
  · obtain ⟨r, rfl⟩ := hi
    rw [jetSlot_apply, jetVariable_sq]
  · rw [jetSlot_unused u P q i hi, zero_mul]

theorem jetSlot_eps : jetSlot p u P q (u q) = ε := by
  rw [jetSlot_apply, jetVariable, ite_eq_left rfl]

theorem jetSlot_other (i : I) (hi : i ≠ u q) : (jetSlot p u P q i).snd = 0 := by
  by_cases hn : i ∈ Set.range u
  · obtain ⟨r, rfl⟩ := hn
    rw [jetSlot_apply, jetVariable, ite_eq_right (show r ≠ q from fun h => hi (congrArg u h))]
    rfl
  · rw [jetSlot_unused u P q i hn]
    rfl

theorem jetSlot_order (p : Nat.Primes) (k j l : ℕ) :
    ((p.val ^ (k + 1) : ℕ) : DualNumber (PrefixRing p j l)) = 0 := by
  have he : ((p.val ^ (k + 1) : ℕ) : PrefixRing p j l) = 0 := by
    have h : (p.val : PrefixRing p j l) = 0 := by
      simpa only [map_natCast, map_zero] using
        congrArg (algebraMap (ZMod p.val) (PrefixRing p j l)) (ZMod.natCast_self p.val)
    rw [Nat.cast_pow, h, zero_pow (Nat.succ_ne_zero k)]
  simpa only [map_natCast, map_zero] using
    congrArg (algebraMap (PrefixRing p j l) (DualNumber (PrefixRing p j l))) he

variable [Fintype I]

theorem jetSlot_prefix (g : Γ) :
    Selmer.SwitchRing.«prefix» (jetSlot p u P q) (jetSlot_sq u P q)
      (jetSlot_order p k j l) g =
      ∏ i, ∏ h, (1 + jetVariable (ZMod p.val) (j - 1) P q (i, h)) ^
        switchPowers g (u (i, h)) := by
  rw [prefix_apply, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map u))]
  · rw [Finset.prod_map, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun h _ => ?_
    rw [jetSlot_apply, nsmul_eq_mul]
    exact (pow_square_zero (R := DualNumber (C₀))
      (x := jetVariable (ZMod p.val) (j - 1) P q (i, h))
      (jetVariable_sq _ _ _ _) (switchPowers g (u (i, h)))).symm
  · intro i _ hi
    have hn : i ∉ Set.range u := by
      rintro ⟨r, rfl⟩
      exact hi (Finset.mem_map.mpr ⟨r, Finset.mem_univ _, rfl⟩)
    rw [jetSlot_unused u P q i hn, smul_zero, add_zero]

variable [DecidableEq I]

/-- Exactly the `readAt` homomorphism with constants factoring through ρ. -/
def jetRead (k : ℕ) (ρ : R →+* ZMod p.val) (u : (Fin j × Fin l) ↪ I) (P : Finset (Fin j × Fin l)) (q : (Fin j × Fin l)) :
    GroupRing R (Selmer.SwitchRing.Switches I (p.val ^ (k + 1))) →+*
      DualNumber (C₀) :=
  readAt ((algebraMap (C₀) (DualNumber (C₀))).comp ((algebraMap (ZMod p.val) (C₀)).comp ρ))
    (jetSlot p u P q) (jetSlot_sq u P q) (jetSlot_order p k j l)

local notation "κ" => jetBase (ZMod p.val) (Fin j × Fin l) (j - 1)
local notation "θ" => jetVariable (ZMod p.val) (j - 1) P q
variable (ρ : R →+* ZMod p.val)

theorem jetRead_apply (a : GroupRing R (Γ)) :
    jetRead k ρ u P q a =
      ∑ g : Γ, (κ) (ρ (coeff a g)) *
        ∏ i, ∏ h, (1 + (θ) (i, h)) ^ switchPowers g (u (i, h)) := by
  change (∑ g : Γ, (κ) (ρ (coeff a g)) *
    Selmer.SwitchRing.«prefix» (jetSlot p u P q) (jetSlot_sq u P q)
      (jetSlot_order p k j l) g) = _
  simp only [jetSlot_prefix]

theorem jetRead_snd (a : GroupRing R (Γ)) (hq : q ∉ P) :
    (jetRead k ρ u P q a).snd = polynomial (j - 1)
      (stepCoeff P q (squareCoeff (fun g => ρ (coeff a g))
        (fun g i h => switchPowers g (u (i, h))))) := by
  rw [jetRead_apply, ← jetPolynomial_snd _ _ _ _ hq]
  let c := fun g : Γ => ρ (coeff a g)
  let n := fun (g : Γ) (i : Fin j) (h : Fin l) => switchPowers g (u (i, h))
  have he := square_expansion (R := DualNumber (C₀)) (fun g => (κ) (c g)) n (θ)
    (fun i => jetVariable_sq _ _ _ i)
  apply congrArg TrivSqZeroExt.snd
  refine he.trans (Finset.sum_congr rfl fun T _ => ?_)
  exact congrArg (· * ∏ i ∈ T, (θ) i)
    (map_squareCoeff (S := DualNumber (C₀)) (κ) c n T).symm

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.prefix_algebraMap
#print axioms ECPoints.Conductor.HaarFinite.jetSlot_sq
#print axioms ECPoints.Conductor.HaarFinite.jetSlot_eps
#print axioms ECPoints.Conductor.HaarFinite.jetSlot_other
#print axioms ECPoints.Conductor.HaarFinite.jetRead_snd
