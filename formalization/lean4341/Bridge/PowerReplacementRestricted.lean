import Bridge.PowerReplacementLevel

/-!
# Split tests only on supported, non-exceptional histories

Every partial row extends to a full row of the same array. Testing
the divisors of completed conductors is therefore sufficient. No
estimate over arbitrary auxiliary conductors is required.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)

namespace Strip
variable {X : Fin m → Type} [∀ i, Fintype (X i)] (B : Strip E p d m X)
variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S) (n : Fin m → ℕ)
  (I : Fin m → Split.Band)
  (read : ∀ i, (I i).Reads (Split.lower E p (n i)) (B.intervals.prime i) (B.w i))
  (screen : ∀ (i : Fin m) (y : Row X), ¬ F.exceptional B.prior T y →
    Split.Regular E p (n i) S (B.prior i y) (I i))

include odd hi covers read screen in
theorem stopped_on :
    moment (weight B.w) (fun y => (B.batch y).assignment.rank)
      (F.exceptional B.prior T) ≤
      ((1/3)^m * 2^B.base.rank + 11/2) * (∑ y, weight B.w y) := by
  have h := B.intervals.checked.stopped odd hi B.base.rank fun y => (B.batch y).start.le
  have he : B.intervals.model.alive m = fun y => ¬B.intervals.failed y := by
    funext y
    change (∀ i : Fin m, i.val < m → B.intervals.test i y) =
      (¬∃ i : Fin m, ¬B.intervals.test i y)
    simp only [Fin.isLt,true_implies,not_exists,not_not]
  rw [he] at h
  have charge (y : Row X) (fail : B.intervals.failed y) : F.exceptional B.prior T y := by
    obtain ⟨i,fail⟩ := fail
    by_contra hn
    have reg := screen i y hn
    rw [← B.prior_eq] at reg
    exact fail (B.intervals.test_of_regular odd hi S covers i y _ _ (read i) reg)
  exact (moment_anti _ _ B.intervals.model.nonneg charge).trans h

end Strip

namespace ArrayData
variable (A : ArrayData E p d m)

theorem prime_exists : Nonempty A.PrimeRow := by
  by_contra! h
  have hz := A.total_pos
  simp only [Finset.univ_eq_empty, Finset.sum_empty, lt_self_iff_false] at hz

theorem extend_primes (s : Finset (Fin m)) (q : (A.pick s).PrimeRow) :
    ∃ r : A.PrimeRow, ∀ j, (r (atIndex s j)).val = (q j).val := by
  obtain ⟨z⟩ := A.prime_exists
  let f : Fin m → Nat.Primes :=
    Function.extend (atIndex s) (fun j => (q j).val) (fun i => (z i).val)
  have he (j) : f (atIndex s j) = (q j).val :=
    (atIndex_mono s).injective.extend_apply _ _ j
  have good (i) : f i ∈ (A.panel i).band.eligible (A.panel i).K := by
    by_cases a : ∃ j, atIndex s j = i
    · obtain ⟨j,rfl⟩ := a
      rw [he]
      exact (q j).property
    · rw [show f i = (z i).val from Function.extend_apply' _ _ _ a]
      exact (z i).property
  exact ⟨fun i => ⟨f i,good i⟩,he⟩

theorem complete_pick (s : Finset (Fin m)) (q : (A.pick s).PrimeRow) (B : ℕ)
    (ram : ∀ v, ramified v A.base.seed → v.val ∣ B) :
    ∃ r : A.PrimeRow, (A.pick s).conductorProduct q ∣ A.completed B r := by
  obtain ⟨r,hr⟩ := A.extend_primes s q
  refine ⟨r,Nat.mul_dvd_mul (A.base.product_dvd ∅ ram) ?_⟩
  let e : Fin s.card ↪ Fin m := ⟨atIndex s,(atIndex_mono s).injective⟩
  let f : Fin m → ℕ := fun i => (r i).val.val
  have h := Finset.prod_dvd_prod_of_subset (Finset.univ.map e) Finset.univ f
    (Finset.subset_univ _)
  rw [Finset.prod_map] at h
  apply dvd_trans _ h
  apply dvd_of_eq
  exact Finset.prod_congr rfl fun j _ => congrArg Subtype.val (hr j).symm

namespace Levels

variable {A} (L : A.Levels) {U : Type*} {good : ℕ → Prop}
  (F : BadFields U good) (T : ℕ) (S : Finset Nat.Primes) (B : ℕ)

def Supported : Prop :=
  ∀ (i : Fin m) (q : A.PrimeRow) (P : ℕ), P ∣ A.completed B q →
    (∀ u, F.bad u → T ≤ F.disc u → ¬rad (F.support u) ∣ P) →
    Split.Regular E p (L.h i) S P (L.band i)

theorem of_detects (detect : ∀ i, Split.Detects E p (L.h i) S (L.band i) F T) :
    L.Supported F T S B :=
  fun i _ P _ safe => (detect i).regular P safe

end Levels
end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.complete_pick
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.Levels.of_detects
