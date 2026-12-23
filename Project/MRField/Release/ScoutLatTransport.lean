import MRField.Release.ScoutLatInstances

/-!
# Change the coordinates on just one side

Only the parameter must be intertwined. The two group actions need
not be isomorphic. Pull the second action through the chosen coordinates.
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

structure Coordinates (E : AddMonoid.End N) (F : AddMonoid.End W) where
  iso : N ≃+ W
  send (x : N) : iso (E x) = F (iso x)

namespace Coordinates
variable (i : Coordinates E F)

theorem undo (x : W) : i.iso.symm (F x) = E (i.iso.symm x) := by
  apply i.iso.injective
  rw [i.send,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

def inv : Coordinates F E where
  iso := i.iso.symm
  send := i.undo

def thenTo {U : Type} [AddCommGroup U] {H : AddMonoid.End U}
    (j : Coordinates F H) : Coordinates E H where
  iso := i.iso.trans j.iso
  send x := by simp only [AddEquiv.trans_apply,i.send,j.send]

def reindex (f : Scale D E l) : Scale D F l where
  out := i.iso.toAddMonoidHom.comp f.out
  back := f.back.comp i.iso.symm.toAddMonoidHom
  onto := i.iso.surjective.comp f.onto
  forward x := by
    change i.iso (f.out (D x)) = F (i.iso (f.out x))
    rw [f.forward,i.send]
  reverse y := by
    change f.back (i.iso.symm (F y)) = D (f.back (i.iso.symm y))
    rw [i.undo,f.reverse]
  turn y := by
    change i.iso (f.out (f.back (i.iso.symm y))) = _
    rw [f.turn]
    exact (powers i.iso.toAddMonoidHom i.send l _).trans
      (congrArg (F^l) (i.iso.apply_symm_apply y))

theorem back_out (f : Scale D E l) (x : M) :
    (i.reindex f).back ((i.reindex f).out x) = f.back (f.out x) :=
  congrArg f.back (i.iso.symm_apply_apply _)

def unitScale : Scale E F 0 where
  out := i.iso.toAddMonoidHom
  back := i.iso.symm.toAddMonoidHom
  onto := i.iso.surjective
  forward := i.send
  reverse := i.undo
  turn x := by rw [pow_zero]; exact i.iso.apply_symm_apply x

theorem automatic (a : DiscreteAction G N) : i.unitScale.Preserves a := by
  intro g x hx
  have e : x = 0 := i.iso.injective ((show i.iso x = 0 from hx).trans (map_zero i.iso).symm)
  change i.iso (a.act g x) = 0
  rw [e,map_zero,map_zero]

def action (a : DiscreteAction G N) := i.unitScale.action a (i.automatic a)

theorem acts (a : DiscreteAction G N) : Carries i.unitScale a (i.action a) :=
  i.unitScale.carries a _ (fun g x => (i.iso.symm_apply_apply _).trans
    (congrArg (a.act g) (i.iso.symm_apply_apply x).symm))

theorem carries (h : Carries L ρ α) : Carries (i.reindex L) ρ (i.action α) where
  out g x := by
    change i.iso (L.out (ρ.act g x)) = _
    rw [h.out]
    exact (i.acts α).out g _
  back g y := by
    change L.back (i.unitScale.back ((i.action α).act g y)) = _
    rw [(i.acts α).back,h.back]
    rfl

end Coordinates

end MRScout.Lattice
#print axioms MRScout.Lattice.Coordinates.carries
#print axioms MRScout.Lattice.Coordinates.back_out
