import MRField.Release.ScoutLatRank
import MRField.Release.ScoutLatMatch

/-!
# Adjoint summands have matching coordinates, including after an index change

A fixed bound on a kernel cannot hide unequal exponential growth.
Compare one sufficiently high level in each direction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 5500
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
open Graph
variable {p a : ℕ} [hp : Fact p.Prime]

theorem compare {i j b : ℕ}
    (h : ∀ r : ℕ, (p^i)^r ≤ (p^j)^r * (p^i)^b) : p^i ≤ p^j := by
  let r := i*b+1
  have e := h r
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_add,Nat.pow_le_pow_iff_right hp.out.one_lt] at e
  apply Nat.pow_le_pow_right hp.out.pos
  by_contra! h₀
  have m : (j+1)*r ≤ i*r := Nat.mul_le_mul_right r h₀
  rw [Nat.add_mul,one_mul] at m
  exact (Nat.not_succ_le_self (j*r+i*b)) (by
    rw [Nat.succ_eq_add_one,Nat.add_assoc]
    exact le_trans m e)

namespace Projector
variable (u v : Projector D l) {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {B : Family D (Additive Kˣ)}

theorem kernel_finite (sd : Surjective D) (fin : ∀ r, Finite (level D r)) :
    Finite u.operator.ker := by rw [← level.one];exact u.scale.finite sd (fin _)

theorem inequality (hd : poly p a D = 0) (adj : u.Adjoint v B) (bd : Bounded B c)
    (fin : ∀ r, Finite (level D r)) : Nat.card v.operator.ker ≤ Nat.card u.operator.ker := by
  have := u.kernel_finite B.onto fin
  have := v.kernel_finite B.onto fin
  obtain ⟨i,hi⟩ := size_elementary (kernel_exponent (v.scale.descends hd))
  obtain ⟨j,hj⟩ := size_elementary (kernel_exponent (u.scale.descends hd))
  rw [hi,hj]
  apply Lattice.compare (b := c+l)
  intro r
  rw [← hi,← hj]
  exact u.growth v adj bd fin r

theorem same_rank (hd : poly p a D = 0) (adj : u.Adjoint v B) (bd : Bounded B c)
    (fin : ∀ r, Finite (level D r)) : Nat.card v.operator.ker = Nat.card u.operator.ker :=
  le_antisymm (u.inequality v hd adj bd fin)
    (v.inequality u hd adj.transpose (transpose_bound bd fin) fin)

theorem coordinates (I : Index u.operator t) (hd : poly p a D = 0)
    (ex : Exhausts D) (adj : u.Adjoint v B) (bd : Bounded B c)
    (fin : ∀ r, Finite (level D r)) : Nonempty (Coordinates v.operator I.operator) := by
  have := u.kernel_finite B.onto fin
  have := v.kernel_finite B.onto fin
  obtain ⟨j⟩ := match_kernels (v.scale.descends hd) (u.scale.descends hd)
    (v.scale.onto_param B.onto) (u.scale.onto_param B.onto)
    (ex.descend v.scale) (ex.descend u.scale) (u.same_rank v hd adj bd fin)
  obtain ⟨i⟩ := match_quotient (u.scale.descends hd) (u.scale.onto_param B.onto)
    (ex.descend u.scale) (fun _ => u.scale.finite B.onto (fin _)) I
  exact ⟨j.thenTo i⟩

end Projector
end MRScout.Lattice
#print axioms MRScout.Lattice.compare
#print axioms MRScout.Lattice.Projector.inequality
#print axioms MRScout.Lattice.Projector.same_rank
#print axioms MRScout.Lattice.Projector.coordinates
