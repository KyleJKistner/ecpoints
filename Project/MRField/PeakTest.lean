import MRField.PeakMap

/-! # Using the surviving second digit and the whole first quotient in the same test -/
noncomputable section
set_option autoImplicit false
namespace MRField.FinitePair
open MRChecks MRChecks.Power MRChecks.Scored
variable {R V W M N X Y L : Type} [CommRing R] [AddCommGroup V] [AddCommGroup W]
    [Module R V] [Module R W] [AddCommGroup X] [AddCommGroup Y]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
    {π : R} {d k l colors : ℕ}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

def through (u : V →ₗ[R] W) (red : Generators.Reduction (p := p) π W Y) :
    Generators.Reduction (p := p) π V Y where
  val := red.val.comp u.toAddMonoidHom
  scalar := red.scalar
  zero := red.zero
  linear a x := (congrArg red.val (map_smul u a x)).trans (red.linear _ _)

variable {D : Data π l k colors L M N} {t : Table k L} {c : Fin colors}
   {B : Set (Fin k)} {f : N →ₗ[R] W}

def Peak.test (H : Peak (D.Q t c B) f π d)
    (first : Generators.Reduction (p := p) π (D.P t c B) X)
    (second : Generators.Reduction (p := p) π W Y)
    (onto : Function.Surjective first.val)
    (ker : ∀ y, second.val y = 0 → y ∈ multiples π 1 W)
    (pair : X →ₗ[ZMod p] Y →ₗ[ZMod p] ZMod p)
    (sep : ∀ y, y ≠ 0 → ∃ x, pair x y ≠ 0) : D.Test t c B p where
  X := X
  Y := Y
  x := first
  y := through H.divide second
  onto := onto
  survives := by
    obtain ⟨u,hu⟩ := H.hit
    exact ⟨u,fun h => hu (ker _ h)⟩
  eval := pair
  separates := sep

theorem Peak.unique (H : Peak (D.Q t c B) f π d) (reg : regular π W)
    {x : D.Q t c B} {y : W} (e : π^H.h • y = f x.val) : y = H.divide x :=
  reg H.h (e.trans (H.eq x).symm)

end MRField.FinitePair
#print axioms MRField.FinitePair.Peak.test
#print axioms MRField.FinitePair.Peak.unique
