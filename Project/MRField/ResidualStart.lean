import MRField.IndependentLabels
import MRField.SimpleCard

/-!
# Linear initial cost with no global compatibility assumption
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace MRField.Ambient
open SAV Isogeny Orbit Change
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
  {p a l : ℕ} [hp : Fact p.Prime]
  (N : Candidates A p a l) {φ : GK k →* Indices p a} {hc : IsLocallyConstant φ}
variable (H : Block N) (θ : Labels k p a) (s : Finset Marked)

def rnk := Nat.log p (Nat.card (space N H θ s))
def baseSize := Nat.card (fixedPool (neutral N).action H.H (Good A p))
def stepSize (A : AbVar k) (p a : ℕ) [Fact p.Prime] :=
  Nat.card (D A p a k).ker ^ (Coeff.e p a + 1)

theorem all_killed (x : space N H θ s) : p • x = 0 :=
  Subtype.ext (funext fun g => (neutral N).killed_first (H.killed (x.prop.2.1 g)))

theorem rank_power : Nat.card (space N H θ s) = p ^ rnk N H θ s := by
  have := finite_space N H θ s
  exact Kernel.size_via (all_killed N H θ s)

theorem cost_size :
    Nat.card (space N H θ s) ≤ baseSize N H * stepSize A p a ^ s.card := by
  refine (@staged_bound k N.Space _ _ _ (neutral N).action H.H (Good A p)
    (cut N H θ) s (block_unramified N H) (block_finite N H) (good_primes A p)
    (fun v _ => (small_cut N H θ v).1)).trans ?_
  apply Nat.mul_le_mul_left
  have h := Finset.prod_le_prod' (s := s)
    (f := fun v => Nat.card (cut N H θ v)) (g := fun _ => stepSize A p a)
    (fun v _ => (small_cut N H θ v).2)
  rw [Finset.prod_const] at h
  exact h

theorem dominated {p : ℕ} (h : p.Prime) (n : ℕ) : n ≤ p ^ n :=
  n.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h.two_le n)

theorem start :
    rnk N H θ s ≤ baseSize N H + stepSize A p a * s.card := by
  apply (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
  rw [← rank_power,pow_add p (baseSize N H) (stepSize A p a * s.card),pow_mul p (stepSize A p a) s.card]
  exact (cost_size N H θ s).trans (Nat.mul_le_mul (dominated hp.out _)
    (Nat.pow_le_pow_left (dominated hp.out _) _))

theorem increase (v : Marked) :
    rnk N H θ (insert v s) ≤ rnk N H θ s + stepSize A p a := by
  apply (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
  rw [← rank_power,pow_add p (rnk N H θ s) (stepSize A p a),← rank_power]
  exact (@step_bound k N.Space _ _ _ (neutral N).action H.H (Good A p) (cut N H θ) s v
    (block_unramified N H) (finite_space N H θ s) (small_cut N H θ v).1).trans
    (Nat.mul_le_mul_left _ ((small_cut N H θ v).2.trans (dominated hp.out _)))

end MRField.Ambient
#print axioms MRField.Ambient.start
#print axioms MRField.Ambient.increase
