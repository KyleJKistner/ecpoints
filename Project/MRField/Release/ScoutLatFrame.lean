import MRField.Release.ScoutLatAutomatic
import MRField.Release.ScoutLatApprox

/-!
# A common presentation on a chosen lattice

Only the first lattice subgroup is prescribed. We choose coordinates
on the opposite summand and transport its action. The opposite action
need not preserve the given subgroup.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2850000
set_option maxRecDepth 5500
namespace MRScout.Lattice
open MRField MRScout.Tower Function
open scoped Classical
variable {M N Z W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup W]
  {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {l t c r : ℕ}
variable {G : Type} [Group G] [TopologicalSpace G]
  {ρ σ : DiscreteAction G M} {α β : DiscreteAction G N} {γ : DiscreteAction G W}
  {L : Scale D E l} {R : Scale D E t} {P : Family D Z} {s : G → Z → Z}
namespace Primary
variable {p e : ℕ} (h : Ramified ρ D p e)
local notation "X" => AddCommGroup.primaryComponent M p
local notation "j" => AddSubgroup.subtype (AddCommGroup.primaryComponent M p)
local notation "A" => operator p D
open MRScout.Reduction
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {J : Family D (Additive Kˣ)} {χ : G → Additive Kˣ → Additive Kˣ}

structure Frame (h : Ramified ρ D p e) (σ : DiscreteAction G M) (J : Family D Z)
    (E : AddMonoid.End N) (l t : ℕ) where
  one : Scale (operator p D) E l
  two : Scale (operator p D) E t
  act₁ : DiscreteAction G N
  act₂ : DiscreteAction G N
  left : Carries one (action p ρ) act₁
  right : Carries two (action p σ) act₂
  fit : Fits (form h J) one two
  returns₁ : Returns ρ one
  returns₂ : Returns σ two

variable {a : ℕ} [Fact p.Prime]
    (u v : Projector (operator p D) l) (I : Index u.operator t)
    (hu : Realized ρ D u.e) (hv : Realized σ D v.e)

def frame (h' : Ramified σ D p e) (hd : poly p a D = 0)
    (base : Pass.Law J ρ σ χ) (bd : Bounded J c) (fin : ∀ r, Finite (level D r))
    (adj : u.Adjoint v (form h J))
    (hi : I.Invariant (u.action _ (hu.commutes h))) :
    Frame h σ J I.operator (l+t) l := by
  let i := (u.coordinates v I (restrict_poly p hd) (exhausts h) adj
    (bound h bd) (fun n => finite p (fin n))).some
  exact {
    one := u.first I
    two := u.second v I i
    act₁ := I.action _ hi
    act₂ := i.action (v.action _ (hv.commutes h'))
    left := u.transfer _ (stable p base.left) _ I hi
    right := i.carries (v.carries _ _)
    fit := u.fit v I i adj
    returns₁ := change u I hu base.left
    returns₂ := reindex i (project v hv)
  }

namespace Frame

variable {h} (Q : Frame h σ J E l t)

def pairing : Family E (Additive Kˣ) := pull (form h J) Q.one Q.two

omit [CharZero K] [IsAlgClosed K] [Fact p.Prime] in
theorem bound (bd : Bounded J c) : Bounded Q.pairing (c+l+t) :=
  Lattice.bound _ _ _ Q.fit (Primary.bound h bd)

omit [CharZero K] [IsAlgClosed K] [Fact p.Prime] in
theorem law (base : Pass.Law J ρ σ χ) : Pass.Law Q.pairing Q.act₁ Q.act₂ χ :=
  Lattice.law (Primary.law h base) Q.left Q.right

def cover (bd : Bounded J c) : Cover Q.pairing (parameter Q.pairing (c+l+t)) (c+l+t) :=
  quotient _ _ (Q.bound bd)

omit [CharZero K] [IsAlgClosed K] in
theorem ramified (hd : poly p a D = 0) : Ramified Q.act₁ E p (Coeff.e p a) :=
  of_poly (Q.one.descends (restrict_poly p hd)) (Q.left.stable (stable p h.stable))

def duality (bd : Bounded J c) (fin : ∀ r, Finite (level D r)) (r : ℕ) :
    level (parameter Q.pairing (c+l+t)) r ≃+ (level E r →+ Additive Kˣ) :=
  Perfect.perfect (Q.cover bd) r (Q.one.finite (form h J).onto (finite p (fin _)))
    (Q.one.finite (form h J).onto (finite p (fin _)))

end Frame
end Primary
end MRScout.Lattice
#print axioms MRScout.Lattice.Primary.frame
#print axioms MRScout.Lattice.Primary.Frame.ramified
#print axioms MRScout.Lattice.Primary.Frame.duality
