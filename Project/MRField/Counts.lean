import Mathlib.Data.Set.Card.Arithmetic
import MRField.PrimeLower
import MRField.Scale

/-!
# Comparing the actual Hecke conductor count with squarefree sums
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Primes
open Finset Ray
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S D : Finset (FinPlace K)} {X : ℝ}

def w (n : ℕ) (v : FinPlace K) : ℝ := Ray.weight n v

def domain (S : Finset (FinPlace K)) (X : ℝ) :=
  (Cond.finite_primes K ⌊X⌋₊).toFinset \ S

theorem mem_domain (hx : 0 ≤ X) {v : FinPlace K} :
    v ∈ domain S X ↔ q v ≤ X ∧ v ∉ S := by
  rw [domain,Finset.mem_sdiff,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Nat.le_floor_iff hx,q]

theorem full (S : Finset (FinPlace K)) (hx : 0 ≤ X) :
    Full S (domain S X) X := fun _ h hv => (mem_domain hx).mpr ⟨hv,h⟩

theorem out (S : Finset (FinPlace K)) (X : ℝ) : Disjoint (domain S X) S :=
  sdiff_disjoint

def partialCount (S D : Finset (FinPlace K)) (n : ℕ) (X : ℝ) :=
  ⋃ t ∈ (Euler.window q D X : Set (Finset (FinPlace K))), base S n t

theorem part_finite (S D : Finset (FinPlace K)) (hn : n ≠ 0) (X : ℝ) :
    (partialCount S D n X).Finite :=
  (Euler.window q D X).finite_toSet.biUnion (fun t _ => base_finite _ t hn)

@[simp] theorem support_norm (t : Finset (FinPlace K)) :
    (Ray.norm t : ℝ) = Euler.val q t := by simp [Ray.norm,Euler.val,q]

theorem exact_mass (hs : Regular n S) (hn : n ≠ 0) (hd : Disjoint D S) (X : ℝ) :
    ((partialCount S D n X).ncard : ℝ) = (allowed S n).ncard * Euler.mass q (w n) D X := by
  have hdisj : (Euler.window q D X : Set (Finset (FinPlace K))).PairwiseDisjoint (base S n) := by
    intro t _ r _ h
    exact Set.disjoint_left.mpr fun ψ ht hr => h (ht.2.symm.trans hr.2)
  have hfin := (Euler.window q D X).finite_toSet
  rw [partialCount,hfin.ncard_biUnion (fun t _ => base_finite S t hn) hdisj,
    finsum_mem_eq_finite_toFinset_sum _ hfin,finite_toSet_toFinset,Nat.cast_sum,Euler.mass,mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [exact_count hs.good hn (Disjoint.mono_left (Euler.mem_window.mp ht).1 hd),
    Nat.cast_mul,Nat.cast_prod]
  rfl

def characters (K : Type) [Field K] [NumberField K] (n : ℕ) (X : ℕ) : Set (Hecke K) :=
  {ψ | ψ ^ n = 1 ∧ Cond.size ψ ≤ X}

def total (K : Type) [Field K] [NumberField K] (n : ℕ) (X : ℕ) : ℝ :=
  (characters K n X).ncard

theorem upper_count (hs : Regular n S) (hn : n ≠ 0) (hd : Disjoint D S)
    (x : ℕ) (hf : Full S D x) :
    total K n x ≤ (allowed S n).ncard * Euler.mass q (w n) D x := by
  rw [← exact_mass hs hn hd]
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ (part_finite _ _ hn _)
  rintro ψ ⟨h,hx⟩
  obtain ⟨B,_,hb⟩ := cutoff hs hn
  have he : Euler.val q (Cond.ram ψ \ S) ≤ (x:ℝ) := by
    rw [← support_norm]
    exact Nat.cast_le.mpr ((hb ψ h).1.trans hx)
  refine Set.mem_iUnion₂.mpr ⟨Cond.ram ψ \ S,?_,h,rfl⟩
  apply Euler.mem_window.mpr
  exact ⟨fun v hv => hf v (mem_sdiff.mp hv).2
    ((Euler.val_mem (fun v => (large v).le) hv).trans he),he⟩

theorem lower_count (hs : Regular n S) (hn : n ≠ 0) :
    ∃ B : ℕ, 0 < B ∧ ∀ x : ℕ, ∀ D, Disjoint D S →
      (allowed S n).ncard * Euler.mass q (w n) D ((x:ℝ)/B) ≤ total K n x := by
  obtain ⟨B,hB,h⟩ := cutoff hs hn
  refine ⟨B,hB,fun x D hd => ?_⟩
  rw [← exact_mass hs hn hd]
  apply Nat.cast_le.mpr
  apply Set.ncard_le_ncard _ (Ray.finite_support hn K x)
  intro ψ hψ
  obtain ⟨t,ht,hp,he⟩ := Set.mem_iUnion₂.mp hψ
  refine ⟨hp,(h ψ hp).2.trans ?_⟩
  have hi := (Euler.mem_window.mp ht).2
  rw [le_div_iff₀ (by positivity : 0 < (B:ℝ)),← support_norm,← Nat.cast_mul] at hi
  rw [he]
  exact Nat.cast_le.mp hi

end Primes
end MRField
#print axioms MRField.Primes.exact_mass
#print axioms MRField.Primes.lower_count
