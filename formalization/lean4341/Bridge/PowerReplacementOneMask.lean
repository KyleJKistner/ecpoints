import Bridge.PowerReplacementMeasure

/-!
# A common exceptional event for all patterns

The visible product at any stage of any retained row divides the
product of the base hits and all the original primes. This lets us
charge the exceptional event on the same prime row for every pattern.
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

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation)

variable (s : Finset (Fin m))

theorem picked_dvd (x : A.On s) :
    (A.pick s).conductorProduct ((A.pick s).unpack (A.chosen s x)).1 ∣
      A.conductorProduct (A.core x.val).1 := by
  let e : Fin s.card ↪ Fin m := ⟨atIndex s,(atIndex_mono s).injective⟩
  let f : Fin m → ℕ := fun i => (x.val i).1.val.val
  have h := Finset.prod_dvd_prod_of_subset (Finset.univ.map e) Finset.univ f
    (Finset.subset_univ _)
  rw [Finset.prod_map] at h
  exact Nat.mul_dvd_mul_left (A.base.product ∅) h

theorem old_dvd (x : A.On s) (i : Fin s.card) :
    (A.pick s).prior i ((A.pick s).unpack (A.chosen s x)).1 ∣
      A.conductorProduct (A.core x.val).1 :=
  ((A.pick s).prior_dvd i _).trans (A.picked_dvd s x)

variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)

def rare := F.exceptional (fun _ : Unit => A.conductorProduct) T

theorem rare_of_picked (x : A.On s)
    (h : F.exceptional (A.pick s).prior T ((A.pick s).unpack (A.chosen s x)).1) :
    A.rare F T (A.core x.val).1 := by
  obtain ⟨i,u,hu,large,dvd⟩ := h
  exact ⟨(),u,hu,large,dvd.trans (A.old_dvd s x i)⟩

theorem charge_picked :
    mass (A.pick s).primeWeight (F.exceptional (A.pick s).prior T) *
      (∑ y, A.adjustment s y) ≤
    mass (A.conditioned s) (fun x => A.rare F T (A.core x.val).1) := by
  rw [← (A.pick s).exceptional Orientation.north F T]
  change mass ((A.pick s).measure Orientation.north)
    (fun y => F.exceptional (A.pick s).prior T ((A.pick s).unpack y).1) * _ ≤ _
  rw [← A.conditioned_mass Orientation.north s]
  exact mass_mono (A.conditioned_nonneg s) (A.rare_of_picked s F T)

variable (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i ∈ s, Split.Detects E p (A.panel i).n S (A.panel i).band F T)

include odd hi covers detect in
theorem tail_conditioned {u δ : ℚ}
    (window : Window u δ (c₃ E p) (s.card + A.base.hits.card) s.card)
    (small : 1580*δ ≤ 337*u) (r : ℕ) :
    mass (A.conditioned s) (fun x => r ≤ A.rawRank D x.val) ≤
      mass (A.conditioned s) (fun x => A.rare F T (A.core x.val).1) +
      (13/2) * (∑ x, A.conditioned s x) / 2^r := by
  have b := (A.pick s).tail D F T odd hi S covers (fun i => detect _ (positions s i).property)
    window small r
  have h := mul_le_mul_of_nonneg_right b
    (Finset.sum_nonneg (s := Finset.univ) fun y _ => A.adjustment_nonneg s y)
  rw [add_mul,div_mul_eq_mul_div,mul_assoc (13/2 : ℚ),← A.conditioned_total s] at h
  simp only [A.rank_on D s]
  rw [A.conditioned_mass D s (fun y => r ≤ (A.pick s).rank D y)]
  exact h.trans (add_le_add_left (A.charge_picked s F T) _)

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.old_dvd
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.tail_conditioned
