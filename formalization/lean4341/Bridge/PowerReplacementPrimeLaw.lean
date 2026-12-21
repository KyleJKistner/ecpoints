import Bridge.PowerReplacementBand

/-!
# Uniformly marking a weighted set of split primes

Each split prime carries the same finite set of markings. Uniform
conditional weights on the markings restore the original prime law.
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

namespace Split.Band
variable (I : Band) (K : IntermediateField ℚ QB) (Y : Type) [Fintype Y]

abbrev eligible := I.primes.filter (All K)
abbrev Selection := ↥(I.eligible K) × Y
def readPrime (x : I.Selection K Y) := x.1.val
def divide (x : I.Selection K Y) := I.ω x.1.val / (Fintype.card Y : ℚ)

omit [Fintype Y] in
theorem belongs (x : I.Selection K Y) : I.readPrime K Y x ∈ I.primes :=
  (Finset.mem_filter.mp x.1.property).1

omit [Fintype Y] in
theorem splits (x : I.Selection K Y) : All K (I.readPrime K Y x) :=
  (Finset.mem_filter.mp x.1.property).2

theorem nonnegative (h : ∀ q ∈ I.primes, 0 ≤ I.ω q) (x : I.Selection K Y) :
    0 ≤ I.divide K Y x := div_nonneg (h _ (I.belongs K Y x)) (Nat.cast_nonneg _)

theorem restore (pos : 0 < Fintype.card Y) :
    I.Reads K (I.readPrime K Y) (I.divide K Y) := by
  refine ⟨I.belongs K Y,?_⟩
  intro v hv
  rw [Fintype.sum_prod_type]
  by_cases h : All K v
  · let u : I.eligible K := ⟨v,Finset.mem_filter.mpr ⟨hv,h⟩⟩
    rw [ite_eq_left h,Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
    · simp only [readPrime,u,ite_true,divide,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr pos.ne')]
    · intro r _ ne
      have hn : r.val ≠ v := fun e => ne (Subtype.ext e)
      exact Finset.sum_eq_zero fun y _ => ite_eq_right hn
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro r _
    have hn : r.val ≠ v := fun e => h (e ▸ (Finset.mem_filter.mp r.property).2)
    exact Finset.sum_eq_zero fun y _ => ite_eq_right hn

end Split.Band
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Split.Band.restore
