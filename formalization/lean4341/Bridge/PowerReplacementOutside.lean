import Bridge.PowerReplacementProduct

/-!
# Independent labels outside the selected slots

The set I of randomized sites may be any finite set. The action of
the seed, kept places and all other labels remain unchanged. At each
active site we pay only its actual width, which can be one or two.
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

namespace Assignment
variable (B : Assignment E p d) (I : Finset Nat.Primes)

abbrev Inputs (p : Nat.Primes) (d : ℕ) (I : Finset Nat.Primes) :=
  ↥I → Sampling.Cyclic p (d+1)

def vary (z : Inputs p d I) : Assignment E p d :=
  {B with label := fun v => if h : v.val ∈ I then z ⟨v.val,h⟩ else B.label v}

/-- The test seen at a site receiving a new label. -/
def testLabel (v : Nat.Primes) (t : Sampling.Cyclic p (d+1)) : Prop :=
  v ∈ active E p B.seed ∧ t ^ Nat.card (inertiaImage p d B.seed v) = 1

def factor (v : Nat.Primes) : ℚ := if B.hit v then 2^width E p v else 1

def cost (v : Nat.Primes) (t : Sampling.Cyclic p (d+1)) : ℚ :=
  if B.testLabel v t then 2^width E p v else 1

def fixedPart : ℚ := 2^(c₃ E p) * ∏ v ∈ B.kept \ I, B.factor v

theorem fixedPart_nonneg : 0 ≤ B.fixedPart I := by
  apply mul_nonneg (by positivity)
  refine Finset.prod_nonneg fun v _ => ?_
  unfold factor
  split <;> positivity

variable (z : Inputs p d I)

theorem hit_inside (v : ↥I) :
    (B.vary I z).hit v.val ↔ B.testLabel v.val (z v) := by
  unfold hit testLabel
  constructor
  · rintro ⟨h,ha,he⟩
    exact ⟨ha,by simpa only [vary,dite_eq_left v.property] using he⟩
  · rintro ⟨ha,he⟩
    exact ⟨B.covers _ (.inl ha),ha,by simpa only [vary,dite_eq_left v.property] using he⟩

theorem hit_outside {v : Nat.Primes} (h : v ∉ I) :
    (B.vary I z).hit v ↔ B.hit v := by
  simp only [hit,vary,dite_eq_right h]

theorem factor_inside (v : ↥I) :
    (B.vary I z).factor v.val = B.cost v.val (z v) := by
  unfold factor cost
  rw [B.hit_inside I z v]

theorem split_cost :
    2^(c₃ E p + ∑ v ∈ (B.vary I z).outside ∅, width E p v) =
    B.fixedPart I * ∏ v : ↥I, B.cost v.val (z v) := by
  let R := B.vary I z
  have hU : R.outside ∅ = ((B.kept \ I) ∪ I).filter R.hit := by
    ext v
    rw [R.mem_outside,Finset.mem_filter,and_iff_left (Set.notMem_empty _),
      iff_comm,and_iff_right_iff_imp]
    intro h
    have hv : v ∈ B.kept := R.covers v (.inl (R.active_of_hit h))
    by_cases hi : v ∈ I
    · exact Finset.mem_union_right _ hi
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv,hi⟩)
  change (2:ℚ)^(c₃ E p + ∑ v ∈ R.outside ∅, width E p v) = _
  rw [hU,pow_add,← Finset.prod_pow_eq_pow_sum,Finset.prod_filter]
  change (2:ℚ)^(c₃ E p) * (∏ v ∈ (B.kept \ I) ∪ I, R.factor v) = _
  rw [Finset.prod_union Finset.sdiff_disjoint,← mul_assoc,fixedPart]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun v hv => ?_
    simp only [R,factor,B.hit_outside I z (Finset.mem_sdiff.mp hv).2]
  · rw [← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl fun v _ => B.factor_inside I z v

variable (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)

include odd hi in
theorem width_cost : B.rank ≤ c₃ E p + ∑ v ∈ B.outside ∅, width E p v := by
  obtain ⟨_,β,R⟩ := B.exists_realization odd hi
  rw [rank,B.space_eq odd ∅ R]
  exact initial_cost E p d β R.lc odd ∅ (B.outside ∅) (fun v => by
    rw [B.mem_outside,Set.mem_sdiff,B.effective_iff_hit odd R v])

include odd hi in
theorem rank_cost :
    2^(B.vary I z).rank ≤ B.fixedPart I * ∏ v : ↥I, B.cost v.val (z v) := by
  rw [← B.split_cost I z]
  exact pow_le_pow_right₀ (by norm_num) ((B.vary I z).width_cost odd hi)

end Assignment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Assignment.split_cost
#print axioms ECPoints.PowerLocal.Replacement.Assignment.rank_cost
