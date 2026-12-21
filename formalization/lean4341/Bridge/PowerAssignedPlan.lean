import Bridge.PowerAssignedTable
import Bridge.PowerReplacementBlock

/-!
# Width-two tightness on the marked conductor space

The arithmetic inputs are rows with observed label weights, an encoding
of the surviving draws as exposure histories, one-class tests on those
histories, and the initial budget. The profile comparison and terminal
dimension are consequences.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9400
set_option synthInstance.maxHeartbeats 360000

namespace ECPoints.Conductor.Primitive
open ECPoints.Statement ECPoints.Resample ECPoints.PowerLocal
open ECPoints.PowerLocal.Replacement ECPoints.Global.RelativeVariety
open Selmer.Support Filter HaarFinite
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
  (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)
  {G : Type} [CommGroup G] [Fintype G] (hG : IsPGroup p.val G)
  (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (X : ℝ)

structure AssignedPlan where
  table : SilentTable E p k ℓ X
  I : Type
  [finite : Fintype I]
  Ω : I → Type
  [sample : ∀ i, Fintype (Ω i)]
  Γ : I → Type
  m : I → ℕ
  run : ∀ i, Experiment E p k (m i) (Ω i) (Γ i)
  checked : ∀ i, (run i).Checked
  initial : I → ℕ
  start : ∀ i ω, (run i).level 0 ω ≤ initial i
  budget : ∀ i, (2:ℚ)^(initial i) ≤ 3^(m i)
  put : (Σ i, Ω i) → After table.rows
  keep : Fits (fun x => (run x.1).μ x.2) put (fresh table.rows)
  match_profile : ∀ i ω, (table.output (put ⟨i,ω⟩)).retained =
    ((run i).draw ω).A.retained

attribute [instance] AssignedPlan.finite AssignedPlan.sample

namespace AssignedPlan
variable {E p k ℓ X} (A : AssignedPlan E p k ℓ X)

def omitted : ℚ := 1 - ∑ i, (A.run i).weight
def failure : ℚ := A.omitted + A.table.cost + ∑ i, (A.run i).lost

include odd hG in
theorem weight : ∑ i, (A.run i).weight ≤ 1 := by
  have h := A.keep.total.trans (A.table.total odd hG)
  rw [Fintype.sum_sigma] at h
  exact h

include odd hG in
theorem compare (P : LocalProfile E p k → Prop) :
    uniformProb (MarkedSpace G X) (fun φ => P (profileOf E p k (ℓ.comp φ.1))) ≤
      ((∑ i, mass (A.run i).μ (fun ω => P ((A.run i).draw ω).A.retained) : ℚ) : ℝ)
        + ((A.omitted + A.table.cost : ℚ) : ℝ) := by
  have h := A.table.probability odd hG A.keep P
  rw [mass,Fintype.sum_sigma,Fintype.sum_sigma] at h
  simp_rw [A.match_profile] at h
  exact h

include hG odd hi in
theorem wide {ε : ℝ} (hc : ((A.omitted + A.table.cost : ℚ) : ℝ) ≤ ε)
    (hl : ((∑ i, (A.run i).lost : ℚ) : ℝ) < ε) :
    Nonempty (WideApprox E p k ℓ X ε) := by
  refine ⟨{
    ι := A.I
    blocks := fun i => (A.checked i).block odd hi _ (A.start i) (A.budget i)
    weight := A.weight odd hG
    loss := hl
    labels := fun i ω => ((A.run i).draw ω).A.retained
    endpoint := ?_
    compare := ?_
  }⟩
  · intro i ω
    exact (((A.run i).draw ω).A.retained_dim odd hi).trans ((A.run i).terminal ω).symm
  · intro P
    exact (A.compare odd hG P).trans (add_le_add_right hc _)


include hG odd hi in
theorem tail (n : ℕ) :
    uniformProb (MarkedSpace G X) (fun φ => n ≤ dimension ℓ (family E p k odd ℓ) φ) ≤
      13/2/2^n + (A.failure : ℝ) := by
  simp_rw [dimension_profile E p k odd hi]
  have cmp := A.compare odd hG (fun a => n ≤ profileDim E p k a)
  have hb (i) := (A.checked i).tail odd hi _ (A.start i) (A.budget i) n
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum] at h
  have hr : (∑ i, (A.run i).upper n) ≤ (∑ i, (A.run i).lost) + 13/2/2^n := by
    refine h.trans (add_le_add_right (div_le_div_of_nonneg_right ?_ (by positivity)) _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (A.weight odd hG)
      (by norm_num : (0:ℚ) ≤ 13/2)
  simp_rw [Assignment.retained_dim _ odd hi] at cmp
  have hr' := (Rat.cast_le (K := ℝ)).mpr hr
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Experiment.upper,
    Experiment.rank] at hr' cmp
  rw [failure,Rat.cast_add,Rat.cast_add]
  linarith only [hr',cmp]

end AssignedPlan

def AssignedCounts : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in atTop,
    ∃ A : AssignedPlan E p k ℓ Y, (A.failure : ℝ) < ε

include hi hG in
theorem tight_of_assigned (h : AssignedCounts E p k ℓ) :
    TightAt ℓ (family E p k odd ℓ) := by
  intro ε hε
  obtain ⟨D,hD⟩ := pow_unbounded_of_one_lt ((13/2:ℝ) / (ε/2)) (by norm_num : (1:ℝ) < 2)
  have hs : 13/2 / (2:ℝ)^(D+1) < ε/2 := by
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2^(D+1)),mul_comm]
    exact (div_lt_iff₀ (half_pos hε)).mp
      (hD.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ D)))
  refine ⟨D,?_⟩
  filter_upwards [h _ (half_pos hε)] with Y hy
  obtain ⟨A,hA⟩ := hy
  exact (A.tail odd hi hG (D+1)).trans_lt ((add_lt_add hs hA).trans_eq (add_halves ε))

end ECPoints.Conductor.Primitive

#print axioms ECPoints.Conductor.Primitive.AssignedPlan.compare
#print axioms ECPoints.Conductor.Primitive.AssignedPlan.wide
#print axioms ECPoints.Conductor.Primitive.AssignedPlan.tail
#print axioms ECPoints.Conductor.Primitive.tight_of_assigned
