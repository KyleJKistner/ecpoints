import Bridge.PowerReplacementAssigned

/-!
# Bounds for actual prime-indexed label vectors

The measure first samples the primes with the given weights and a
uniform allowed inertia direction at every selected prime. The labels
on their union with I are a single uniform vector on that union.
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
variable (I : Finset Nat.Primes)
open Assignment (Inputs)

theorem sites_all (c : A.Core) :
    A.sites A.base.kept c = (A.skeleton D c).kept := rfl

theorem label_all (c : A.Core) (z : A.Values A.base.kept c) :
    (A.atSites D A.base.kept c z).label = z :=
  funext fun v => A.atSites_value D A.base.kept c z v.property v.property

theorem marked_nonneg (x : A.Marked I) : 0 ≤ A.markedWeight I x :=
  div_nonneg (Resample.product_nonneg A.primeWeight A.prime_nonneg x.1) (Nat.cast_nonneg _)

variable (hI : I ⊆ A.base.kept)

include hI in
theorem marked_prime (P : A.PrimeRow → Prop) :
    mass (A.markedWeight I) (fun x => P x.1.1) = mass A.primeWeight P :=
  (A.rearrange_mass I (A.Values I) (A.packetAt I hI)
    (fun y => P (A.read I y))).trans (A.law_prime I P)

include hI in
theorem marked_total : (∑ x, A.markedWeight I x) = ∑ q, A.primeWeight q := by
  simpa [mass] using A.marked_prime I hI (fun _ => True)

include hI in
theorem label_count (c : A.Core) :
    Fintype.card (A.Values I c) = (p.val^(d+1))^(m+I.card) := by
  rw [Fintype.card_congr (A.packetAt I hI c)]
  unfold Packet Inputs Labels
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    ← Nat.card_eq_fintype_card,Sampling.cyclic_card,← pow_add]

theorem direction_count :
    Fintype.card A.Directions = ∏ i, p.val^(A.panel i).n * (p.val-1) := by
  unfold Directions
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => Choice.direction_card p d _ (A.panel i).le

include hI in
theorem marked_formula (x : A.Marked I) :
    A.markedWeight I x = A.primeWeight x.1.1 /
      ((∏ i, p.val^(A.panel i).n * (p.val-1) : ℕ) : ℚ) /
      (((p.val^(d+1))^(m+I.card) : ℕ) : ℚ) := by
  change A.primeWeight x.1.1 / Fintype.card A.Directions / Fintype.card (A.Values I x.1) = _
  rw [A.label_count I hI,A.direction_count]

variable (B : ℕ)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (ram : ∀ v, ramified v A.base.seed → v.val ∣ B)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i, Split.Detects E p (A.panel i).n S (A.panel i).band F T)

include hI odd hi covers detect ram in
theorem marked_product (r : ℕ) :
    mass (A.markedWeight I) (fun x => r ≤ A.markedRank D I x) ≤
      mass A.primeWeight (A.screen B F T) +
      (A.multiplier I + 11/2) * (∑ q, A.primeWeight q) / 2^r :=
  (A.marked_mass D I hI r).trans_le (A.profile_product D I B F T ram odd hi S covers detect r)

include hI odd hi covers detect ram in
theorem marked_tail (room : A.base.load I ≤ A.credit) (r : ℕ) :
    mass (A.markedWeight I) (fun x => r ≤ A.markedRank D I x) ≤
      mass A.primeWeight (A.screen B F T) + (13/2) * (∑ q, A.primeWeight q) / 2^r :=
  (A.marked_mass D I hI r).trans_le
    (A.profile_tail D I B F T ram odd hi S covers detect (A.sufficient I room) r)

include hI odd hi covers detect ram in
theorem marked_fraction (unif : A.Counting) (r : ℕ) :
    rate (fun x => r ≤ A.markedRank D I x) ≤
      rate (A.screen B F T) + (A.multiplier I + 11/2) / 2^r := by
  have e (x : A.Marked I) :
      A.markedWeight I x = 1 /
      ((∏ i, p.val^(A.panel i).n * (p.val-1) : ℕ) : ℚ) /
      (((p.val^(d+1))^(m+I.card) : ℕ) : ℚ) := by
    rw [A.marked_formula I hI,A.one unif]
  have h := A.marked_product D I hI B F T ram odd hi S covers detect r
  rw [scale _ _ _ e,scale _ _ _ (A.one unif),A.marked_total I hI] at h
  apply le_of_mul_le_mul_left _ A.total_pos
  rw [mul_add,← mul_div_assoc,mul_comm _ (A.multiplier I + 11/2)]
  exact h

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.marked_formula
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.marked_product
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.marked_tail
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.marked_fraction
