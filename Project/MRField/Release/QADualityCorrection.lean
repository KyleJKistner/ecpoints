import MRField.Release.ScoutLatTransport
import MRField.Release.ScoutLatIndex

/-!
# Viewing the right correction as a lattice index

The radical on the common coordinate group gives an actual index at
the cost of the frame. Move its source back along the coordinate
isomorphism. Both composites are pure powers of the parameter.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
namespace QADuality.Lattices
open MRField MRScout.Lattice MRScout.Tower MRScout.Reduction
open scoped Classical
variable {M N W Z : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup W] [AddCommGroup Z]
    {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End W} {b : ℕ}

def before (i : Coordinates D E) (f : Scale E F b) : Scale D F b where
  out := f.out.comp i.iso.toAddMonoidHom
  back := i.iso.symm.toAddMonoidHom.comp f.back
  onto := f.onto.comp i.iso.surjective
  forward x := (congrArg f.out (i.send x)).trans (f.forward _)
  reverse x := (congrArg i.iso.symm (f.reverse x)).trans (i.undo _)
  turn x := (congrArg f.out (i.iso.apply_symm_apply (f.back x))).trans (f.turn x)

theorem before_composite (i : Coordinates D E) (f : Scale E F b)
    (hf : ∀ y, f.back (f.out y) = (E^b) y) (x : M) :
    (before i f).back ((before i f).out x) = (D^b) x := by
  change i.iso.symm (f.back (f.out (i.iso x))) = _
  rw [hf]
  exact (i.inv.unitScale.out_pow b (i.iso x)).trans
    (congrArg (D^b) (i.iso.symm_apply_apply x))

variable (P : Family E Z) {c : ℕ} (h : Bounded P c)

def radical (h : Bounded P c) : Index E c :=
  ⟨rad P c,fun _ => invariant P,h c⟩

def correction (i : Coordinates D E) (h : Bounded P c) : Scale D (parameter P c) c :=
  before i (radical P h).scale

theorem correction_out (i : Coordinates D E) (x : M) :
    (correction P i h).out x = (quotient P c h).q (i.iso x) := rfl

theorem correction_back (i : Coordinates D E) (x : M) :
    (correction P i h).back ((correction P i h).out x) = (D^c) x :=
  before_composite i _ (radical P h).composite x

#print axioms before_composite
#print axioms radical
#print axioms correction_out
#print axioms correction_back
end QADuality.Lattices
