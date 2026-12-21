import Bridge.PowerReplacementRestricted

/-!
# The product bound using full-order split tests

The sites, their effective probabilities and the common completed
support event are the same as in the projected array. Both the lower
and the single-class upper split counts concern the original band at
the full marking level. The restricted form only requests regularity
for supported divisors of completed rows.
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
namespace ArrayData.Levels
variable {A : ArrayData E p d m} (L : A.Levels) (D : Orientation)

def change (I : Finset Nat.Primes) (z : Inputs p d I) : (A.changeBase I z).Levels where
  h := L.h
  band := L.band
  le := L.le
  cut := L.cut
  good := L.good

variable {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i, Split.Detects E p (L.h i) S (L.band i) F T)

section
variable (B : ℕ) (ram : ∀ v, ramified v A.base.seed → v.val ∣ B)
  (ok : L.Supported F T S B)

include odd hi covers ram ok in
theorem stopped_pick_on (s : Finset (Fin m)) :
    moment ((A.pick s).measure D) ((A.pick s).rank D)
      (F.exceptional ((A.pick s).strip D).prior T) ≤
    ((1/3)^s.card * 2^A.base.rank + 11/2) * (∑ q, (A.pick s).primeWeight q) := by
  rw [← (A.pick s).total_marked D]
  refine ((A.pick s).strip D).stopped_on F T odd hi S covers (L.h ∘ atIndex s)
    (L.band ∘ atIndex s) (fun i => L.reads (atIndex s i)) ?_
  intro i y safe
  let q := ((A.pick s).unpack y).1
  obtain ⟨r,hr⟩ := A.complete_pick s q B ram
  have hd := ((A.pick s).prior_dvd i q).trans hr
  exact ok (atIndex s i) r _ hd fun u hu large dvd => safe ⟨i,u,hu,large,dvd⟩

include odd hi covers ram ok in
theorem array_moment_on :
    moment A.joint (A.rawRank D) (fun x => A.rare F T (A.core x).1) ≤
      (A.reduction * 2^A.base.rank + 11/2) * (∑ q, A.primeWeight q) := by
  rw [A.sum_moment,← A.combine]
  refine Finset.sum_le_sum fun s _ => ?_
  let H := (A.pick s).rank D
  let R := F.exceptional ((A.pick s).strip D).prior T
  have hr : (fun x : A.On s => A.rawRank D x.val) = H ∘ A.chosen s :=
    funext (A.rank_on D s)
  have b := mul_le_mul_of_nonneg_right (L.stopped_pick_on D F T odd hi S covers B ram ok s)
    (Finset.sum_nonneg (s := Finset.univ) fun y _ => A.adjustment_nonneg s y)
  rw [mul_assoc,← A.conditioned_total s,A.conditioned_chance s] at b
  rw [hr]
  have hc : ∀ x : A.On s, (R ∘ A.chosen s) x → A.rare F T (A.core x.val).1 :=
    A.rare_of_picked s F T
  apply (moment_anti _ _ (A.conditioned_nonneg s) hc).trans
  rw [A.conditioned_moment D s H R]
  exact b

end

include odd hi covers detect in
theorem stopped_pick (s : Finset (Fin m)) :
    moment ((A.pick s).measure D) ((A.pick s).rank D)
      (F.exceptional ((A.pick s).strip D).prior T) ≤
    ((1/3)^s.card * 2^A.base.rank + 11/2) * (∑ q, (A.pick s).primeWeight q) :=
  L.stopped_pick_on D F T odd hi S covers 0 (fun _ _ => dvd_zero _)
    (L.of_detects F T S 0 detect) s

include odd hi covers detect in
theorem array_moment :
    moment A.joint (A.rawRank D) (fun x => A.rare F T (A.core x).1) ≤
      (A.reduction * 2^A.base.rank + 11/2) * (∑ q, A.primeWeight q) :=
  L.array_moment_on D F T odd hi S covers 0 (fun _ _ => dvd_zero _)
    (L.of_detects F T S 0 detect)

variable (I : Finset Nat.Primes) (hI : I ⊆ A.base.kept) (B : ℕ)
  (ram : ∀ v, ramified v A.base.seed → v.val ∣ B)

include odd hi covers ram in
theorem profile_moment_on (ok : L.Supported F T S B) :
    moment (A.law I) (A.profileRank D I) (fun x => A.screen B F T (A.read I x)) ≤
      (A.multiplier I + 11/2) * (∑ q, A.primeWeight q) := by
  have hn : 0 < (Fintype.card (Inputs p d I) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [A.law_moment,div_le_iff₀ hn]
  have bound (z : Inputs p d I) :
      moment A.joint ((A.changeBase I z).rawRank D) (fun x => A.screen B F T (A.core x).1) ≤
        (A.reduction * 2^(A.base.vary I z).rank + 11/2) * (∑ q, A.primeWeight q) := by
    have le : ∀ x : A.Raw, (A.changeBase I z).rare F T (A.core x).1 → A.screen B F T (A.core x).1 :=
      fun x => A.screen_of_rare I B F T ram z (A.core x).1
    exact (moment_anti _ _ A.joint_nonneg le).trans
      ((L.change I z).array_moment_on D F T odd hi S covers B ram ok)
  apply (Finset.sum_le_sum (s := Finset.univ) fun z _ => bound z).trans
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (A.base.rank_sum I odd hi) A.reduction_nonneg
  have h₂ := mul_le_mul_of_nonneg_right
    (add_le_add_left h₁ ((Fintype.card (Inputs p d I) : ℚ) * (11/2))) A.total_pos.le
  exact h₂.trans_eq (by unfold multiplier; ring)

include odd hi covers detect ram in
theorem profile_moment :
    moment (A.law I) (A.profileRank D I) (fun x => A.screen B F T (A.read I x)) ≤
      (A.multiplier I + 11/2) * (∑ q, A.primeWeight q) :=
  L.profile_moment_on D F T odd hi S covers I B ram (L.of_detects F T S B detect)

include odd hi covers detect ram hI in
theorem marked_product (r : ℕ) :
    mass (A.markedWeight I) (fun x => r ≤ A.markedRank D I x) ≤
      mass A.primeWeight (A.screen B F T) +
      (A.multiplier I + 11/2) * (∑ q, A.primeWeight q) / 2^r := by
  rw [A.marked_mass D I hI,← A.law_prime I]
  exact (moment_tail _ _ _ (A.law_nonneg I) r).trans (add_le_add_right
    (div_le_div_of_nonneg_right (L.profile_moment D F T odd hi S covers detect I B ram)
      (by positivity)) _)

end ArrayData.Levels
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.Levels.array_moment
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.Levels.profile_moment
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.Levels.marked_product

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.Levels.profile_moment_on
