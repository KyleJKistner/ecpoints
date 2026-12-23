import MRField.FaceDigits

/-! # The reduced set is the actual joint image, including any relation between the two signs -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1070000
namespace MRField.FinitePair
open MRChecks MRChecks.Power MRChecks.Scored Submodule
variable {k l p colors : ℕ} [Fact p.Prime] {L R M N G : Type}
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {π : R}
namespace Data
variable {D : Data π l k colors L M N} {t : Table k L} {c : Fin colors}
    {B : Set (Fin k)} {H : Finset (Fin k)} {z : L} {x : G → M} {y : G → N}

structure Occurs (D : Data π l k colors L M N) (t : Table k L)
    (c : Fin colors) (B : Set (Fin k)) (H : Finset (Fin k)) (z : L)
    (x : G → M) (y : G → N) : Prop where
  sub : ↑H ⊆ B
  seen : z ∈ t H
  actual : D.pairs c H z = decode (encode π l x y)

namespace Occurs
variable (o : D.Occurs t c B H z x y)

include o in
theorem inside (g : G) : x g ∈ D.P t c B ∧ y g ∈ D.Q t c B :=
  D.member t c B o.sub o.seen (o.actual.symm ▸ present π l x y g)

def primal (g : G) : D.P t c B := ⟨x g,(o.inside g).1⟩
def dual (g : G) : D.Q t c B := ⟨y g,(o.inside g).2⟩

variable (W : D.Test t c B p)
def pair (g : G) : W.X × W.Y := (W.x.val (o.primal g),W.y.val (o.dual g))

theorem image (a : depth D.left t) (b : depth D.right t) :
    W.read H z = Set.range (o.pair W) := by
  apply Set.ext
  intro r
  constructor
  · rintro ⟨u,v,h,rfl⟩
    rw [o.actual] at h
    obtain ⟨g,hg,hg'⟩ := read_back h
    refine ⟨g,Prod.ext ?_ ?_⟩
    · exact reduction_eq W.x (Scored.floor _ _ a c B) (o.primal g) u hg
    exact reduction_eq W.y (Scored.floor _ _ b c B) (o.dual g) v hg'
  rintro ⟨g,rfl⟩
  refine ⟨o.primal g,o.dual g,?_,rfl⟩
  rw [o.actual]
  exact present π l x y g

end Occurs
end Data
end MRField.FinitePair
#print axioms MRField.FinitePair.Data.Occurs.image
