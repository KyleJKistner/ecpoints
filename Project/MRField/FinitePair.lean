import MRChecks.Selected

/-! # Pairing the two scored lattices at the finite level where the pairing survives

This variant of Twin uses the actual residual spaces. It does not ask
for an integral form with values in the global cyclotomic integer ring.
The two maps may have different images. Only the first must be onto.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.FinitePair
open MRChecks MRChecks.Power MRChecks.Scored Submodule
variable {k l p colors : ℕ} [Fact p.Prime] {L R M N : Type}
    [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    {π : R}

structure Data (π : R) (l k colors : ℕ) (L M N : Type)
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] where
  first : Grade π l M
  second : Grade π l N
  pairs : Fin colors → Finset (Fin k) → L → Set (M × N)

namespace Data
variable (D : Data π l k colors L M N) (t : Table k L) (c : Fin colors) (B : Set (Fin k))

def left : Side π l k colors L M := ⟨D.first,fun c H z => Prod.fst '' D.pairs c H z⟩
def right : Side π l k colors L N := ⟨D.second,fun c H z => Prod.snd '' D.pairs c H z⟩
abbrev P := lattice D.left t c B
abbrev Q := lattice D.right t c B

theorem member {H : Finset (Fin k)} (sub : ↑H ⊆ B) {z : L} (hz : z ∈ t H)
    {x : M} {y : N} (xy : (x,y) ∈ D.pairs c H z) : x ∈ D.P t c B ∧ y ∈ D.Q t c B := by
  constructor
  · exact (le_sup_left : span R (values D.left t c B) ≤ D.P t c B)
      (subset_span (R := R) (s := values D.left t c B) ⟨H,sub,z,hz,(x,y),xy,rfl⟩)
  exact (le_sup_left : span R (values D.right t c B) ≤ D.Q t c B)
    (subset_span (R := R) (s := values D.right t c B) ⟨H,sub,z,hz,(x,y),xy,rfl⟩)

structure Test (p : ℕ) [Fact p.Prime] where
  X : Type
  Y : Type
  [ax : AddCommGroup X]
  [ay : AddCommGroup Y]
  [mx : Module (ZMod p) X]
  [my : Module (ZMod p) Y]
  x : Generators.Reduction (p := p) π (D.P t c B) X
  y : Generators.Reduction (p := p) π (D.Q t c B) Y
  onto : Function.Surjective x.val
  survives : ∃ b, y.val b ≠ 0
  eval : X →ₗ[ZMod p] Y →ₗ[ZMod p] ZMod p
  separates : ∀ v : Y, v ≠ 0 → ∃ u, eval u v ≠ 0

attribute [instance] Test.ax Test.ay Test.mx Test.my
namespace Test
variable {D t c B} (W : D.Test t c B p)

def read (H : Finset (Fin k)) (z : L) : Set (W.X × W.Y) :=
  {w | ∃ (u : D.P t c B) (v : D.Q t c B),
    (u.val,v.val) ∈ D.pairs c H z ∧ w = (W.x.val u,W.y.val v)}

def space (I : Set (Fin k)) :=
  span (ZMod p) {w | ∃ H : Finset (Fin k), ↑H = I ∧ ∃ z ∈ t H, w ∈ W.read H z}

def common (n : ℕ) : Bipair.System p k where
  X := W.X
  Y := W.Y
  pairing := W.eval
  separates := W.separates
  U := W.space
  remaining I J := n - (1 + (I ∪ J).ncard)

theorem generates (a : depth D.left t) (b : depth D.right t) (n : ℕ)
    {U V : Set (Fin k)} (leftIn : U ⊆ B) (rightIn : V ⊆ B)
    (left : score D.left t U = score D.left t B)
    (right : score D.right t V = score D.right t B) :
    Bipair.generates (W.common n) U V := by
  refine Generators.both π _ U V W.x W.y
    (Scored.generates _ _ a leftIn left c) (Scored.floor _ _ a c B)
    (Scored.generates _ _ b rightIn right c) (Scored.floor _ _ b c B)
    W.onto W.survives ?_ ?_
  · rintro u ⟨H,sub,z,hz,⟨x,y⟩,mem,e⟩
    change x = u.val at e
    subst x
    let v : D.Q t c B := ⟨y,(D.member t c B (sub.trans leftIn) hz mem).2⟩
    refine ⟨H,sub,W.y.val v,?_⟩
    change (W.x.val u,W.y.val v) ∈ W.space ↑H
    exact subset_span ⟨H,rfl,z,hz,u,v,mem,rfl⟩
  rintro v ⟨H,sub,z,hz,⟨x,y⟩,mem,e⟩
  change y = v.val at e
  subst y
  let u : D.P t c B := ⟨x,(D.member t c B (sub.trans rightIn) hz mem).1⟩
  refine ⟨H,sub,W.x.val u,?_⟩
  change (W.x.val u,W.y.val v) ∈ W.space ↑H
  exact subset_span ⟨H,rfl,z,hz,u,v,mem,rfl⟩

end Test
end Data
end MRField.FinitePair
#print axioms MRField.FinitePair.Data.Test.generates
