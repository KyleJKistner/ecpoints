import MRChecks.Translation
import Mathlib.Basic.Real.Basic

/-!
# Weighted single-coordinate marginals of a translated finite grid

All coordinates except one can enter an arbitrary real weight. Full
translation invariance of the readings suffices. Different old histories
can have different finite groups and different weights.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Fiber

open Finset MRChecks.Translation

variable {p : ℕ} [Fact p.Prime]

/-- A model over an arbitrary old history. Weight includes the distribution
of this history, division by the fiber size, all old masks, and all the
other centered coordinates. There is no requirement of positivity. -/
structure Model (p : ℕ) [Fact p.Prime] where
  Sample : Type
  [finite : Fintype Sample]
  label : Sample → ZMod p
  weight : Sample → ℝ
  move : ∀ a : ZMod p, ∃ e : Sample ≃ Sample,
    ∀ s, label (e s) = label s + a ∧ weight (e s) = weight s

attribute [instance] Model.finite

def mass (S : Model p) (a : ZMod p) : ℝ :=
  ∑ s : S.Sample, if S.label s = a then S.weight s else 0

theorem equal (S : Model p) (a : ZMod p) : mass S 0 = mass S a := by
  obtain ⟨e,h⟩ := S.move a
  apply Fintype.sum_equiv e
  intro s
  rw [(h s).1, (h s).2]
  simp

/-- Joining histories keeps the required permutation property. -/
def join {I : Type} [Fintype I] (S : I → Model p) : Model p where
  Sample := (i : I) × (S i).Sample
  label := fun s => (S s.1).label s.2
  weight := fun s => (S s.1).weight s.2
  move := by
    intro a
    choose e he using fun i => (S i).move a
    refine ⟨Equiv.sigmaCongrRight e, ?_⟩
    rintro ⟨i,s⟩
    exact he i s

theorem join_mass {I : Type} [Fintype I] (S : I → Model p) (a : ZMod p) :
    mass (join S) a = ∑ i, mass (S i) a := by
  unfold mass
  exact Fintype.sum_sigma _

variable {Ω Cell Pad : Type} [Fintype Ω] [DecidableEq Cell] [DecidableEq Pad]

/-- An increment at the distinguished coordinate leaves the weighted
product at all other coordinates unchanged. -/
def from_grid (φ : Ω → Pad → Cell → ZMod p)
    (j : Pad) (c : Cell) (weight : Ω → ℝ)
    (other : ∀ u v, (∀ i t, (i,t) ≠ (j,c) → φ u i t = φ v i t) → weight u = weight v)
    (fullGrid : ∀ z, z ∈ translations φ) : Model p where
  Sample := Ω
  label := fun s => φ s j c
  weight := weight
  move := by
    intro a
    obtain ⟨e,he⟩ := fullGrid (Pi.single j (Pi.single c a))
    refine ⟨e,fun s => ⟨?_,other _ _ ?_⟩⟩
    · simp [he]
    · intro i t h
      by_cases b : i = j
      · subst i
        have hn : t ≠ c := fun ht => h (Prod.ext rfl ht)
        simp [he,hn]
      · simp [he,b]

/-- The same form as the translation lemma, now producing a model that
can be mixed across old histories. -/
def from_slots {Part Slot V G : Type} [Fintype Cell] [Fintype Part] [Fintype Pad]
    [AddCommGroup V] [Module (ZMod p) V]
    (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p) (F : G → Slot → V)
    (l r : Cell → Part → Slot)
    (inj : Function.Injective (fun a : Cell × Part => (l a.1 a.2, r a.1 a.2)))
    (detected : ∀ u, ∃ (j : Part) (x y : Slot → V),
      x ∈ Submodule.span (ZMod p) (Set.range F) ∧
      y ∈ Submodule.span (ZMod p) (Set.range F) ∧
      (∀ i, i ≠ l u j → x i = 0) ∧ (∀ i, i ≠ r u j → y i = 0) ∧
      B (x (l u j)) (y (r u j)) ≠ 0)
    (φ : Ω → Pad → Cell → ZMod p)
    (moves : ∀ (a : Pad) (g h : G),
      Pi.single a (fun u => ∑ j, B (F g (l u j)) (F h (r u j))) ∈ translations φ)
    (j : Pad) (c : Cell) (weight : Ω → ℝ)
    (other : ∀ u v, (∀ i t, (i,t) ≠ (j,c) → φ u i t = φ v i t) → weight u = weight v) :
    Model p :=
  from_grid φ j c weight other (full B F l r inj detected φ moves)

end MRChecks.Fiber
#print axioms MRChecks.Fiber.equal
#print axioms MRChecks.Fiber.from_slots
