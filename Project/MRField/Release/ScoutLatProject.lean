import MRField.Release.ScoutLatIndex

/-!
# Project first, then change the lattice

A scaled projection e with e² = D^l e gives the two maps onto its image.
An adjoint identity on finite levels is enough. The lattice step can
then use any stable subgroup in a finite level of that image.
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

structure Projector (D : AddMonoid.End M) (l : ℕ) where
  e : AddMonoid.End M
  comm (x : M) : e (D x) = D (e x)
  square (x : M) : e (e x) = (D^l) (e x)

namespace Projector
variable (u : Projector D l)

def operator : AddMonoid.End u.e.range :=
  AddMonoidHom.mk' (fun x => ⟨D x.val,by
    obtain ⟨v,hv⟩ := x.property
    exact ⟨D v,(u.comm v).trans (congrArg D hv)⟩⟩)
    (fun x y => Subtype.ext (map_add D x.val y.val))

def scale : Scale D u.operator l where
  out := u.e.rangeRestrict
  back := u.e.range.subtype
  onto := u.e.rangeRestrict_surjective
  forward x := Subtype.ext (u.comm x)
  reverse _ := rfl
  turn x := by
    obtain ⟨v,rfl⟩ := u.e.rangeRestrict_surjective x
    have e := powers u.e.rangeRestrict (E := u.operator) (D := D)
      (fun i => Subtype.ext (u.comm i)) l v
    refine Eq.trans ?_ e
    apply Subtype.ext
    change u.e (u.e v) = u.e ((D^l) v)
    exact (u.square v).trans (powers u.e u.comm l v).symm

def SelfAdjoint (P : Family D Z) : Prop :=
  ∀ r x y, (D^r) x = 0 → (D^r) y = 0 → P.b r (u.e x) y = P.b r x (u.e y)

theorem fits_self (P : Family D Z) (h : u.SelfAdjoint P) : Fits P u.scale u.scale :=
  symmetric P u.scale h

end Projector

variable (P : Family D Z) (L : Scale D E l) (R : Scale D E t)
  {i j : ℕ} (A : Scale E F i) (B : Scale E F j)

theorem compose (fit : Fits P L R) (normal : ∀ x, A.back (A.out x) = (E^i) x) :
    Fits P (L.comp A) (R.comp B) := by
  intro r x y hx hy
  change P.b r (L.back (A.back (A.out (L.out x)))) (R.back (B.back y)) =
    P.b r x ((D^(l+i)) (R.back (B.back y)))
  have hb := B.upper hy
  rw [normal,L.back_pow,
    exchange P i _ _ (L.upper (L.lower hx)) (R.upper hb),
    ← R.back_pow,fit r x _ hx (iterate E i hb),R.back_pow,pow_add,end_mul]

theorem combined (u : Projector D l) (I : Index u.operator t)
    (adj : u.SelfAdjoint P) (h : Bounded P c) :
    Bounded (pull P (u.scale.comp I.scale) (u.scale.comp I.scale)) (c+(l+t)+(l+t)) :=
  bound _ _ _ (compose P _ _ _ _ (u.fits_self P adj) I.composite) h

end MRScout.Lattice
#print axioms MRScout.Lattice.Projector.scale
#print axioms MRScout.Lattice.compose
#print axioms MRScout.Lattice.combined

