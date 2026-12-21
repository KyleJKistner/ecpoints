import Bridge.HaarFiniteReadRing
import Selmer.SwitchRead

/-!
# Reading selected directions of the actual presentation matrix

Map the original coefficient ring to its residue field. Each selected
switch generator becomes one plus its variable, and every other generator
becomes one. The target is the concrete truncated polynomial ring.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 7900

namespace ECPoints.Conductor.HaarFinite

open Selmer.SwitchRing Selmer.Difference ReadRing
open ECPoints.Statement
open scoped Classical

variable {p : Nat.Primes} {k d j l : ℕ} {I : Type}
local notation "K" => Coef.standard p.val k
local notation "N" => p.val ^ (k + 1)
local notation "Γ" => Selmer.SwitchRing.Switches I (N)

abbrev ArrayRing (p : Nat.Primes) (j l : ℕ) :=
  ReadRing.Poly (ZMod p.val) (Fin j × Fin l) j

local notation "β" => ReadRing.base (ZMod p.val) (Fin j × Fin l) j
local notation "t" => ReadRing.variableAt (ZMod p.val) (Fin j × Fin l) j

def arrayVariable (p : Nat.Primes) (u : Fin j × Fin l ↪ I) : I → ArrayRing p j l :=
  Function.extend u (ReadRing.variableAt (ZMod p.val) (Fin j × Fin l) j) (fun _ => 0)

theorem arrayVariable_apply (p : Nat.Primes) (u : Fin j × Fin l ↪ I) (q : Fin j × Fin l) :
    arrayVariable p u (u q) = ReadRing.variableAt (ZMod p.val) (Fin j × Fin l) j q :=
  u.injective.extend_apply _ _ _

theorem arrayVariable_unused (p : Nat.Primes) (u : Fin j × Fin l ↪ I) (i : I)
    (h : i ∉ Set.range u) : arrayVariable p u i = 0 :=
  Function.extend_apply' _ _ _ h

theorem arrayVariable_sq (p : Nat.Primes) (u : Fin j × Fin l ↪ I) (i : I) :
    arrayVariable p u i ^ 2 = 0 := by
  by_cases h : i ∈ Set.range u
  · obtain ⟨q, rfl⟩ := h
    rw [arrayVariable_apply, pow_two, ReadRing.square]
  · rw [arrayVariable_unused p u i h, pow_two, zero_mul]

theorem arrayRing_order (p : Nat.Primes) (k j l : ℕ) :
    ((p.val ^ (k + 1) : ℕ) : ArrayRing p j l) = 0 := by
  have h : (p.val : ArrayRing p j l) = 0 := by
    simpa only [map_natCast, map_zero] using
      congrArg (ReadRing.base (ZMod p.val) (Fin j × Fin l) j) (ZMod.natCast_self p.val)
  rw [Nat.cast_pow, h, zero_pow (Nat.succ_ne_zero k)]

variable [Fintype I]

theorem prefix_selected (u : Fin j × Fin l ↪ I) (g : Γ) :
    Selmer.SwitchRing.«prefix» (arrayVariable p u) (arrayVariable_sq p u)
      (arrayRing_order p k j l) g =
      ∏ i, ∏ h, (1 + (t) (i, h)) ^ switchPowers g (u (i, h)) := by
  rw [prefix_apply, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map u))]
  · rw [Finset.prod_map, Fintype.prod_prod_type]
    simp only [arrayVariable_apply, pow_square_zero (ReadRing.square _ _ _ _),
      nsmul_eq_mul, switchPowers]
  · intro i _ hi
    have hn : i ∉ Set.range u := by
      rintro ⟨q, rfl⟩
      exact hi (Finset.mem_map.mpr ⟨q, Finset.mem_univ _, rfl⟩)
    rw [arrayVariable_unused p u i hn, smul_zero, add_zero]

variable [DecidableEq I]

def readArray (p : Nat.Primes) (k : ℕ) (u : Fin j × Fin l ↪ I) :
    GroupRing (CycloRing p k) (Selmer.SwitchRing.Switches I (p.val ^ (k + 1))) →+*
      ArrayRing p j l :=
  readAt ((ReadRing.base (ZMod p.val) (Fin j × Fin l) j).comp (Coef.standard p.val k).C.ρ)
    (arrayVariable p u) (arrayVariable_sq p u) (arrayRing_order p k j l)

theorem readArray_generator (u : Fin j × Fin l ↪ I) (i : I) :
    readArray p k u (generator (CycloRing p k) (N) i) = 1 + arrayVariable p u i :=
  readAt_gen _ _ _ _ i

theorem readArray_apply (u : Fin j × Fin l ↪ I) (a : GroupRing (CycloRing p k) (Γ)) :
    readArray p k u a =
      ∑ g : Γ, (β) ((K).C.ρ (coeff a g)) *
        ∏ i, ∏ h, (1 + (t) (i, h)) ^ switchPowers g (u (i, h)) := by
  change (∑ g : Γ, (β) ((K).C.ρ (coeff a g)) *
    Selmer.SwitchRing.«prefix» (arrayVariable p u) (arrayVariable_sq p u)
      (arrayRing_order p k j l) g) = _
  simp only [prefix_selected]

theorem readArray_polynomial (u : Fin j × Fin l ↪ I) (a : GroupRing (CycloRing p k) (Γ)) :
    readArray p k u a =
      polynomial j (squareCoeff (fun g => (K).C.ρ (coeff a g))
        (fun g i h => switchPowers g (u (i, h)))) := by
  rw [readArray_apply, polynomial]
  simp_rw [map_squareCoeff]
  exact square_expansion _ _ _ (ReadRing.square _ _ _)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.arrayRing_order
#print axioms ECPoints.Conductor.HaarFinite.prefix_selected
#print axioms ECPoints.Conductor.HaarFinite.readArray_generator
#print axioms ECPoints.Conductor.HaarFinite.readArray_polynomial
