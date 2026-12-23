import MRField.BlockDrift
import MRField.RankRestriction

/-! # A bounded integer score, determined entirely at the marked place -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l)
variable (H : Block N) (θ η : Labels k p a) (v : Marked)

def budgetSize := stepSize A p a + Nat.card N.parameter.ker

theorem gain_eq :
    gain N H θ v = (Nat.log p (Nat.card (cut N H θ v)) : ℤ) - Nat.log p (Nat.card H.H) :=
  congrArg₂ (fun x y : ℤ => x - y)
    ((congrArg (Kernel.weight p) (size_cut N H θ v)).trans (Kernel.weight_pow hp.out _))
    ((congrArg (Kernel.weight p) (size_block N H)).trans (Kernel.weight_pow hp.out _))

theorem gain_bound :
    |gain N H θ v| ≤ budgetSize N := by
  have h : Nat.log p (Nat.card (cut N H θ v)) ≤ stepSize A p a :=
    ((dominated hp.out _).trans_eq (size_cut N H θ v).symm).trans (small_cut N H θ v).2
  have := first_finite N
  have h' : Nat.log p (Nat.card H.H) ≤ Nat.card N.parameter.ker :=
    ((dominated hp.out _).trans_eq (size_block N H).symm).trans (@sub_card _ _ H.H N.parameter.ker (first_finite N) H.killed)
  rw [gain_eq,abs_le,budgetSize]
  omega

theorem gain_same (he : ∀ g ∈ groupAt k v, θ v g = η v g) :
    gain N H θ v = gain N H η v := by
  unfold gain
  rw [same_cut N H θ η v he]

theorem total_bound (s : Finset Marked) :
    |∑ v ∈ s, (gain N H θ v : ℝ)| ≤ (budgetSize N : ℝ) * s.card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∑ v ∈ s, |(gain N H θ v : ℝ)| ≤ ∑ _ ∈ s, (budgetSize N : ℝ) :=
    Finset.sum_le_sum fun v _ => by exact_mod_cast gain_bound N H θ v
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using h

end MRField.Ambient
#print axioms MRField.Ambient.gain_bound
#print axioms MRField.Ambient.total_bound
