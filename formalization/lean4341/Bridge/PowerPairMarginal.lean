import Bridge.PowerPairTame

/-!
# Divisibility under a subprobability law dominated by marked counting measure
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6400

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open Selmer.Support
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G]
  (p : Nat.Primes) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
  {X : ℝ}

variable [Nontrivial G]

include hp in
theorem comparison :
    ∀ᶠ X : ℝ in atTop, ∀ u : ℕ,
      prob (fun φ : ↥(MarkedSpace G X) => u ∣ tame p hp hG φ) ≤
        (2 * multiplicity p hG) * divProb G {p} X u := by
  have hd := (marked_density p hp hG).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))
  filter_upwards [hd,total_pos p hp hG,eventually_ge_atTop (1 : ℝ)] with X hm ht hx
  change 1 / 2 < (Nat.card ↥(MarkedSpace G X) : ℝ) / total p hG X at hm
  have cmp := (lt_div_iff₀ ht).mp hm
  have hi := total_lower p hG X
  have hn : 0 < (Nat.card ↥(MarkedSpace G X) : ℝ) := by linarith
  have hD : 0 < D_sum G {p} X := by
    have e : (1:ℕ) ∈ Finset.Icc 1 ⌊X⌋₊ := Finset.mem_Icc.mpr
      ⟨le_rfl,Nat.le_floor (by simpa using hx)⟩
    exact lt_of_lt_of_le (by rw [conductorWeight_one];norm_num)
      (Finset.single_le_sum (f:=conductorWeight G {p})
        (fun m _ => conductorWeight_nonneg G _ m) e)
  intro u
  unfold prob divProb
  rw [← mul_div_assoc,div_le_div_iff₀ hn hD]
  refine (mul_le_mul_of_nonneg_right (count p hp hG (zero_le_one.trans hx) u) hD.le).trans ?_
  calc
    _ ≤ multiplicity p hG * D_div_sum G {p} u X * (2 * Nat.card ↥(MarkedSpace G X)) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (multiplicity_pos p hG).le (D_div_sum_nonneg G _ _ _))
    _ = _ := by ring

variable {Ω : Type} (s : Finset Ω) (w : Ω → ℝ)

/-- Testing all subsets lets a sampler use an arbitrary common cell,
history or coupling. Each marginal must be charged at most once. -/
def Dominated (f : Ω → ↥(MarkedSpace G X)) : Prop :=
  ∀ P : ↥(MarkedSpace G X) → Prop, ∑ ω ∈ s.filter (fun ω => P (f ω)), w ω ≤ prob P

end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.comparison
