import MRField.Release.ScoutTower

/-!
# Two maps for a change of lattice or a scaled projection

Only the composite on the smaller representation is prescribed.
Surjectivity on the parameter and finiteness of its levels descend.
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

structure Scale (D : AddMonoid.End M) (E : AddMonoid.End N) (l : ℕ) where
  out : M →+ N
  back : N →+ M
  onto : Surjective out
  forward (x : M) : out (D x) = E (out x)
  reverse (x : N) : back (E x) = D (back x)
  turn (x : N) : out (back x) = (E^l) x

theorem powers (a : M →+ N) (h : ∀ x, a (D x) = E (a x)) (s : ℕ) (x : M) :
    a ((D^s) x) = (E^s) (a x) := by
  induction s with
  | zero => rw [pow_zero,pow_zero];rfl
  | succ s ih => rw [pow_succ',pow_succ' E,end_mul,end_mul,h,ih]

namespace Scale
variable (f : Scale D E l)

theorem out_pow (s : ℕ) (x : M) : f.out ((D^s) x) = (E^s) (f.out x) :=
  powers f.out f.forward s x

theorem back_pow (s : ℕ) (x : N) : f.back ((E^s) x) = (D^s) (f.back x) :=
  powers f.back f.reverse s x

theorem lower {x : M} (h : (D^r) x = 0) : (E^r) (f.out x) = 0 := by
  rw [← f.out_pow,h,map_zero]

theorem upper {x : N} (h : (E^r) x = 0) : (D^r) (f.back x) = 0 := by
  rw [← f.back_pow,h,map_zero]

include f in
theorem onto_param (sur : Surjective D) : Surjective E := by
  intro y
  obtain ⟨x,rfl⟩ := f.onto y
  obtain ⟨w,rfl⟩ := sur x
  exact ⟨f.out w,(f.forward w).symm⟩

theorem lift (sur : Surjective D) {y : N} (hy : (E^r) y = 0) :
    ∃ x, f.out x = y ∧ (D^(r+l)) x = 0 := by
  obtain ⟨x,hx⟩ := level.surj E l (f.onto_param sur) y
  exact ⟨f.back x,(f.turn x).trans hx,f.upper (by rw [pow_add,end_mul,hx,hy])⟩

include f in
theorem finite (sur : Surjective D) (h : Finite (level D (r+l))) : Finite (level E r) := by
  choose x h1 h2 using fun y : level E r => f.lift sur y.property
  let X : level E r → level D (r+l) := fun y => ⟨x y,h2 y⟩
  apply Finite.of_injective X
  intro y z e
  exact Subtype.ext ((h1 y).symm.trans
    ((congrArg f.out (congrArg Subtype.val e)).trans (h1 z)))

def comp (g : Scale E F t) : Scale D F (l+t) where
  out := g.out.comp f.out
  back := f.back.comp g.back
  onto := g.onto.comp f.onto
  forward x := by simp only [AddMonoidHom.comp_apply,f.forward,g.forward]
  reverse x := by simp only [AddMonoidHom.comp_apply,g.reverse,f.reverse]
  turn x := by
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,f.turn,g.out_pow,g.turn,pow_add,end_mul]

theorem composite (g : Scale E F t)
    (hf : ∀ x, f.back (f.out x) = (D^l) x)
    (hg : ∀ x, g.back (g.out x) = (E^t) x) (x : M) :
    (f.comp g).back ((f.comp g).out x) = (D^(l+t)) x := by
  change f.back (g.back (g.out (f.out x))) = _
  rw [hg,f.back_pow,hf,Nat.add_comm,pow_add,end_mul]

end Scale
end MRScout.Lattice
#print axioms MRScout.Lattice.Scale.lift
#print axioms MRScout.Lattice.Scale.finite
#print axioms MRScout.Lattice.Scale.composite

