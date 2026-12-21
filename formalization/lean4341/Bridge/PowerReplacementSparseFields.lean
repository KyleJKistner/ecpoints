import Bridge.CurveInertia
import Bridge.PowerBadWild
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.FieldTheory.Normal.Basic

/-!
# Galois fields of bounded degree with their actual support

Hermite's theorem supplies a finite discriminant window for any fixed predicate.
Normality ensures every rational isomorphism class occurs at most once among
the intermediate fields in this window.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300
set_option synthInstance.maxHeartbeats 130000
namespace ECPoints.Exclusion.Sparse
open Filter Module NumberField
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North
open Selmer.Support
open scoped Classical Topology

abbrev Fields (D : ℕ) :=
  {K : IntermediateField ℚ QB // NumberField K ∧ IsGalois ℚ K ∧ finrank ℚ K ≤ D}

variable {D : ℕ}

theorem equiv_unique {X Y : Fields D} (e : X.val ≃ₐ[ℚ] Y.val) : X = Y := by
  have inc {A B : Fields D} (f : A.val ≃ₐ[ℚ] B.val) : A.val ≤ B.val := by
    let _ : IsGalois ℚ A.val := A.property.2.1
    let g := B.val.val.comp f.toAlgHom
    have he : g.fieldRange = A.val := g.fieldRange_of_normal
    intro x hx
    obtain ⟨y,rfl⟩ := (show x ∈ g.fieldRange from he.ge hx)
    exact (f y).property
  exact Subtype.ext (le_antisymm (inc e) (inc e.symm))

def absDisc (K : Fields D) : ℕ :=
  let _ := K.property.1
  (discr K.val).natAbs

def bounded (D : ℕ) (bad : IntermediateField ℚ QB → Prop) (Y : ℕ) : Set (Fields D) :=
  {K | bad K.val ∧ absDisc K ≤ Y}

theorem bounded_finite (D : ℕ) (bad : IntermediateField ℚ QB → Prop) (Y : ℕ) :
    (bounded D bad Y).Finite := by
  let ι : Fields D → {K : IntermediateField ℚ QB // FiniteDimensional ℚ K} :=
    fun F => let _ := F.property.1; ⟨F.val, inferInstance⟩
  refine Set.Finite.of_finite_image (f := ι) ?_ (fun _ _ _ _ h =>
    Subtype.ext (congrArg (fun u : {K : IntermediateField ℚ QB // FiniteDimensional ℚ K} => u.val) h))
  apply (NumberField.finite_of_discr_bdd QB Y).subset
  rintro _ ⟨F,hF,rfl⟩
  let _ := F.property.1
  change |discr F.val| ≤ (Y : ℤ)
  simpa only [Int.natCast_natAbs] using
    Int.ofNat_le.mpr (show (discr F.val).natAbs ≤ Y from hF.2)

def window (D : ℕ) (bad : IntermediateField ℚ QB → Prop) (Y : ℕ) : Finset (Fields D) :=
  (bounded_finite D bad Y).toFinset

theorem mem_window (bad : IntermediateField ℚ QB → Prop) (Y : ℕ) (K : Fields D) :
    K ∈ window D bad Y ↔ bad K.val ∧ absDisc K ≤ Y :=
  Set.Finite.mem_toFinset _

variable (S : Finset Nat.Primes)

def good (q : ℕ) : Prop := q ∉ S.image Subtype.val

def marks (K : Fields D) : Finset ℕ :=
  let _ := K.property.1
  (Discriminant.outside S K.val).image Subtype.val

theorem marks_ok (K : Fields D) : Admissible (good S) (marks S K) := by
  let _ := K.property.1
  intro q hq
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
  refine ⟨Nat.prime_iff.mp v.property,?_⟩
  intro h
  obtain ⟨w,hw,e⟩ := Finset.mem_image.mp h
  apply ((Discriminant.mem_outside S K.val v).mp hv).1
  exact (show w = v from Subtype.ext e) ▸ hw

theorem marks_rad (K : Fields D) :
    let _ := K.property.1
    rad (marks S K) = Discriminant.radical S K.val := by
  let _ := K.property.1
  exact Finset.prod_image (f := fun a : ℕ => a)
    (show Set.InjOn (fun p : Nat.Primes => p.val) (Discriminant.outside S K.val : Set Nat.Primes)
      from fun _ _ _ _ h => Subtype.ext h)

def constant (D : ℕ) (T : Finset Nat.Primes) : ℕ :=
  (D.factorial * ∏ q ∈ T, q.val) ^ D

theorem constant_pos (D : ℕ) : 0 < constant D S :=
  pow_pos (Nat.mul_pos (Nat.factorial_pos D)
    (Finset.prod_pos (fun q _ => q.property.pos))) _

theorem disc_bound (K : Fields D) : absDisc K ≤ constant D S * rad (marks S K) ^ D := by
  let _ := K.property.1
  have e : rad (marks S K) = Discriminant.radical S K.val := marks_rad S K
  rw [e]
  exact Discriminant.radical_bound S K.val K.property.2.2

end ECPoints.Exclusion.Sparse

#print axioms ECPoints.Exclusion.Sparse.equiv_unique
#print axioms ECPoints.Exclusion.Sparse.bounded_finite
#print axioms ECPoints.Exclusion.Sparse.mem_window
#print axioms ECPoints.Exclusion.Sparse.marks_ok
#print axioms ECPoints.Exclusion.Sparse.marks_rad
#print axioms ECPoints.Exclusion.Sparse.disc_bound
