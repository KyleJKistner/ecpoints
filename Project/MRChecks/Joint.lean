import MRChecks.Readout
import MRChecks.Slots
import MRChecks.Fiber

/-!
# From a stabilized joint span to the translated reading law

The statement on a recorded subspace is separate from the test on a
finite sample. Thus a copy hypothesis is only used for the limit law.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Joint

open Finset Submodule MRChecks.Translation

variable {Slot V K Tag E : Type} [Fintype Slot] [DecidableEq Slot] [DecidableEq Tag]
    [AddCommGroup V] [Field K] [Module K V] [Preorder E]

/-- The finite record needed by the arithmetic test. -/
def isolates (U : Slot → Submodule K V) (J : Submodule K (Slot → V)) : Prop :=
  ∀ j, ∀ v ∈ U j, Pi.single j v ∈ J

theorem recorded (support : Slot → Finset Tag) (U : Slot → Submodule K V)
    (J : Submodule K (Slot → V)) (base : E) (points : E → Slot → Set V)
    (stable : ∀ r ≤ base, ∀ j, span K (points r j) = U j)
    (tags : Function.Injective support)
    (bound : ∀ y ∈ J, ∀ i, y i ∈ U i) (copy : Slots.copies support J base points) :
    isolates U J := by
  intro j v hv
  apply (Slots.independent support U J base points stable tags bound copy _).mpr
  intro i
  by_cases h : i = j
  · subst i; simpa using hv
  · simp [h]

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
  {Pad Cell Part Ω G : Type} [Fintype Pad] [DecidableEq Pad]
  [Fintype Cell] [Fintype Part]

omit [Fintype Slot] in
/-- At finite conductor we need only the recorded inclusion. The scalar
multiplying an increment can even depend on the requested increment. -/
theorem uniform (U : Slot → Submodule (ZMod p) V)
    (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (F : G → Slot → V)
    (l r : Cell → Part → Slot)
    (inj : Function.Injective (fun a : Cell × Part => (l a.1 a.2, r a.1 a.2)))
    (record : isolates U (span (ZMod p) (Set.range F)))
    (nonzero : ∀ c, ∃ j, ∃ u ∈ U (l c j), ∃ v ∈ U (r c j), B u v ≠ 0)
    (φ : Ω → Pad → Cell → ZMod p)
    (moves : ∀ (a : Pad) (g h : G), ∃ b : ZMod p, b ≠ 0 ∧
      b • Pi.single a (fun c => ∑ j, B (F g (l c j)) (F h (r c j))) ∈ translations φ)
    (z : Pad → Cell → ZMod p) : z ∈ translations φ := by
  refine full B F l r inj ?_ φ ?_ z
  · intro c
    obtain ⟨j,u,hu,v,hv,h⟩ := nonzero c
    refine ⟨j,Pi.single (l c j) u,Pi.single (r c j) v,
      record _ _ hu,record _ _ hv,?_,?_,?_⟩
    · exact fun i hi => Pi.single_eq_of_ne hi _
    · exact fun i hi => Pi.single_eq_of_ne hi _
    · simpa using h
  · intro a g h
    obtain ⟨b,hb,hmove⟩ := moves a g h
    exact Readout.normalize φ b _ hb hmove

end MRChecks.Joint
#print axioms MRChecks.Joint.recorded
#print axioms MRChecks.Joint.uniform
