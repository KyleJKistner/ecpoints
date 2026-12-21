import Bridge.FiniteLevel
import Bridge.PointCount
import OAI.NumberTheory.ShaAV.Selmer.Conclusion

/-!
# The two finite level corrections in a Selmer count

Work with the Selmer groups of SAV at every n. The Kummer sequence gives
an exact product without a choice of splitting. Only the point count
needs finite generation. Sha finiteness enters the eventual statements.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ECPoints.Count
open SAV SAV.AbVar Profile

section Descent
variable {k : Type} [Field k] [CharZero k] (A : AbVar k)
  (K : Type) [Field K] [Algebra k K] [NumberField K]
  {n : ℕ} (hn : 0 < n)

include hn in
theorem kummer_card :
    Nat.card (A.Sel K n) =
      Nat.card (FG.Q (A.Point K) n) * Nat.card (FG.mult (A.Sha K) n).ker := by
  have hq : (A.pointSel K hn).ker = (FG.mult (A.Point K) n).range := by
    ext P
    exact A.pointSel_eq_zero K hn P
  have hk : (A.toSha K n).ker = (A.pointSel K hn).range := by
    ext x
    exact A.toSha_eq_zero K hn x
  have hs : (A.toSha K n).range = (FG.mult (A.Sha K) n).ker := by
    ext x
    exact A.mem_range_toSha K hn x
  unfold FG.Q
  rw [← hq,Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (A.pointSel K hn)).toEquiv,
    ← hk,← hs,← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (A.toSha K n)).toEquiv]
  exact (AddSubgroup.card_mul_index _).symm

abbrev tors := ↥(Submodule.torsion ℤ (A.Point K))
abbrev rk := Module.finrank ℤ (A.Point K)
def level (p i : ℕ) := Nat.card (A.Sel K (p^i))
def step (p i : ℕ) := level A K p (i+1) / level A K p i

variable [Module.Finite ℤ (A.Point K)] (p : ℕ) [hp : Fact p.Prime]

theorem level_count (i : ℕ) :
    level A K p i =
      size (tors A K) p i * (p^i)^rk A K * size (A.Sha K) p i := by
  unfold level
  rw [kummer_card A K (level_pos p i),FG.point_count]
  rfl

theorem step_mul (i : ℕ) :
    level A K p (i+1) = level A K p i *
      (p^rk A K * width (tors A K) p i * width (A.Sha K) p i) := by
  rw [level_count,level_count,size_succ,size_succ,pow_succ,mul_pow]
  ring

variable [Finite (A.Sha K)]

theorem positive (i : ℕ) : 0 < level A K p i := by
  let := FG.finite (A.Point K)
  rw [level_count]
  exact Nat.mul_pos (Nat.mul_pos Nat.card_pos (pow_pos (level_pos p i) _)) Nat.card_pos

theorem step_formula (i : ℕ) :
    step A K p i = p^rk A K * width (tors A K) p i * width (A.Sha K) p i := by
  unfold step
  rw [step_mul,Nat.mul_div_cancel_left _ (positive A K p i)]

theorem decreasing : Antitone (step A K p) := by
  let := FG.finite (A.Point K)
  intro i j h
  rw [step_formula,step_formula]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (width_mono (tors A K) p h))
    (width_mono (A.Sha K) p h)

end Descent
end ECPoints.Count
#print axioms ECPoints.Count.kummer_card
#print axioms ECPoints.Count.step_formula
#print axioms ECPoints.Count.decreasing
