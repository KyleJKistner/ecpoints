import MRField.Release.ScoutLatAdjoint

/-!
# Recover the left radical bound from scalar duality

Above the fixed loss c the left radical maps to zero in the perfect
pairing c levels lower. This argument uses no symmetry of the pairing.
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
open MRScout.Reduction
variable (P : Family D Z)

def transpose : Family D Z where
  onto := P.onto
  b n x y := P.b n y x
  left n x y z hx hy hz := P.right n z x y hz hx hy
  right n x y z hx hy hz := P.left n y z x hy hz hx
  balance n x y hx hy := (P.balance n y x hy hx).symm
  step _ x y hx hy := Tower.back P y x hy hx

theorem Projector.Adjoint.transpose {P : Family D Z} {u v : Projector D l}
    (h : u.Adjoint v P) : v.Adjoint u (Lattice.transpose P) :=
  fun r x y hx hy => (h r y x hy hx).symm

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {B : Family D (Additive Kˣ)}

theorem transpose_bound (bd : Bounded B c) (fin : ∀ r, Finite (level D r)) :
    Bounded (transpose B) c := by
  intro n x hx
  obtain ⟨kx,zero⟩ := (mem _).mp hx
  rcases le_total n c with h|h
  · exact up h kx
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' h
  let f := quotient B c bd
  let v : level D r := ⟨(D^c) x,down kx⟩
  have eq : v = 0 := by
    apply Perfect.detects f (fin _) (fin _)
    intro y
    obtain ⟨z,hz⟩ := f.onto y.val
    have highz : (D^(r+c)) z = 0 := high f (by rw [hz]; exact y.property)
    rw [Descend.evaluate f _ _ v.property y.property x z rfl hz]
    exact zero z highz
  exact congrArg (fun v : level D r => v.val) eq

end MRScout.Lattice
#print axioms MRScout.Lattice.Projector.Adjoint.transpose
#print axioms MRScout.Lattice.transpose_bound
