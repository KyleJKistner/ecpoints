import MRField.Release.ScoutLatTransport

/-!
# Projectors on opposite twists

The projection onto the dual summand can be a different endomorphism.
An index change is needed only on the first side. The coordinates for
the other summand are additive and respect the parameter.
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
variable {G : Type} [Group G] [TopologicalSpace G]
  {ρ σ : DiscreteAction G M} {α β : DiscreteAction G N} {γ : DiscreteAction G W}
  {L : Scale D E l} {R : Scale D E t} {P : Family D Z} {s : G → Z → Z}

namespace Projector
variable (u v : Projector D l) (I : Index u.operator t)
    (i : Coordinates v.operator I.operator)

def Adjoint (P : Family D Z) : Prop :=
  ∀ r x y, (D^r) x = 0 → (D^r) y = 0 → P.b r (u.e x) y = P.b r x (v.e y)

def first := u.scale.comp I.scale

def second := i.reindex v.scale

theorem fit (adj : u.Adjoint v P) : Fits P (u.first I) (u.second v I i) := by
  intro r x y hx hy
  let R := u.second v I i
  have ky : (D^r) (R.back y) = 0 := R.upper hy
  have right : v.e (R.back y) = (D^l) (R.back y) := by
    change v.scale.back (v.scale.out (R.back y)) = _
    rw [← i.back_out]
    exact (congrArg R.back (R.turn y)).trans (R.back_pow l y)
  have left : (u.first I).back ((u.first I).out x) = u.e ((D^t) x) :=
    (u.scale.back_pow t (u.scale.out x)).trans (powers u.e u.comm t x).symm
  change P.b r ((u.first I).back ((u.first I).out x)) (R.back y) = P.b r x ((D^(l+t)) (R.back y))
  rw [left,adj _ _ _ (iterate D t hx) ky,
    right,exchange P t _ _ hx (iterate D l ky),Nat.add_comm l t,pow_add,end_mul]

theorem cost (adj : u.Adjoint v P) (bd : Bounded P c) :
    Bounded (pull P (u.first I) (u.second v I i)) (c+(l+t)+l) :=
  bound _ _ _ (u.fit v I i adj) bd

theorem actions (base : Pass.Law P ρ σ s)
    (hu : ρ.stable u.e) (hv : σ.stable v.e)
    (hi : I.Invariant (u.action ρ hu)) :
    Pass.Law (pull P (u.first I) (u.second v I i))
      (I.action _ hi) (i.action (v.action σ hv)) s :=
  law base (u.transfer ρ base.left hu I hi) (i.carries (v.carries σ hv))

end Projector

end MRScout.Lattice
#print axioms MRScout.Lattice.Projector.fit
#print axioms MRScout.Lattice.Projector.cost
#print axioms MRScout.Lattice.Projector.actions
