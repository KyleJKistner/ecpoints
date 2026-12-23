import MRField.Release.QACornerScaled
import MRField.Release.QACornerIntegral

/-! # An inertia test on the actual torsion group

No action on the unramified quotient is prescribed in this cochain
condition. A bound for the lift at each digit comes from reading above
the cost of the scale and using its return.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace QACorner.LocalRule
open MRField MRScout.Lattice
open scoped Classical
variable {H M N : Type} [AddCommGroup M] [AddCommGroup N]
    {D : AddMonoid.End M} {E : AddMonoid.End N} {l : ℕ}
    (S : Set H) (sur : Function.Surjective D)

def vanish (S : Set H) (M : Type) [AddCommGroup M] : AddSubgroup (H → M) where
  carrier := {x | ∀ g ∈ S, x g = 0}
  zero_mem' _ _ := rfl
  add_mem' := fun {_ _} x y g hg => by rw [Pi.add_apply,x g hg,y g hg,zero_add]
  neg_mem' := fun {_} x g hg => by rw [Pi.neg_apply,x g hg,neg_zero]

def unramified : LocalRule D H where
  test := vanish S M
  closed x h g hg := by
    change D (x g) = 0
    rw [h g hg,map_zero]
  step _ x h _ := by
    choose y hy using sur
    refine ⟨fun g => if g ∈ S then 0 else y (x g),fun g hg => ite_eq_left hg,?_⟩
    funext g
    change D (if g ∈ S then 0 else y (x g)) = x g
    split
    · rw [map_zero,h g ‹g ∈ S›]
    · exact hy _

theorem preserves_unramified (R : AddMonoid.End M) :
    (unramified S sur).Preserves R := by
  intro _ x _ hx g hg
  change R (x g) = 0
  rw [hx g hg,map_zero]

variable {p t : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    (s : Scale D E l) (q : Readings (Coeff.pi p t) V E)
local notation "test₀" => unramified S sur
local notation "P" => Readings.condition q (push test₀ s.out s.forward)

theorem unramified_iff (sep : q.Separates) {x : H → V} :
    x ∈ P ↔ ∀ g ∈ S, x g = 0 := by
  constructor
  · intro hx g hg
    apply sep
    intro n
    obtain ⟨_,u,hu,_,eq⟩ := ((test₀).push_mem s.out s.forward).mp (hx n)
    exact (eq g).symm.trans ((congrArg s.out (hu g hg)).trans
      ((map_zero s.out).trans (map_zero (q.value n)).symm))
  intro h n
  apply ((test₀).push_mem s.out s.forward).mpr
  refine ⟨n+l,fun g => s.back (q.value (n+l) (x g)),?_,
    fun g => s.upper (q.killed (n+l) (x g)),fun g => (s.turn _).trans (q.lower n l _)⟩
  intro g hg
  change s.back (q.value (n+l) (x g)) = 0
  rw [h g hg,map_zero,map_zero]

end QACorner.LocalRule
#print axioms QACorner.LocalRule.unramified
#print axioms QACorner.LocalRule.preserves_unramified
#print axioms QACorner.LocalRule.unramified_iff
