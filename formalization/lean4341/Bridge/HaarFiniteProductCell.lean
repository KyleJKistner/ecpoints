import Bridge.HaarFiniteBoxReady

/-!
# Conditional product law in a typical marked sample

The marked observation supplies a representative. Resampling in the
resulting box uses the uniform reduced tame law. Tags can record any
per-site information satisfied by the observed pair.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

namespace ECPoints.Conductor.HaarFinite.Tame
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning
open Function Filter
open scoped Classical Topology

open ECPoints.PowerLocal.Box

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}

/-- The representative belongs to a positive-mass cell. The distribution
inside it factors for every rectangle of local tests. -/
def ProductCell (X : ℝ) (x : Sample G S Y) : Prop :=
  ∀ tag : ↥(occupied X x) → Nat.Primes → G → Prop,
    (∀ i, tag i (occupant X x i) (Split.value x (occupant X x i))) →
    0 < prob (matched X x tag) ∧
    ∀ P : ↥(occupied X x) → Nat.Primes → G → Prop,
      prob (fun y => matched X x tag y ∧
        ∀ i : ↥(occupied X x), ∀ q ∈ Split.support y,
          interval X i.val q → P i q (Split.value y q)) / prob (matched X x tag) =
        ∏ i : ↥(occupied X x), prob (fun z : ↥(intervalPairs G S X i.val (tag i)) =>
          P i z.val.1 z.val.2)

theorem BoxReady.product {X : ℝ} {x : Sample G S Y} (h : BoxReady X x) :
    ProductCell X x := by
  intro tag ht
  exact ⟨matched_pos X x tag h.large h.simple h.budget ht,
    sample_rectangle_ratio X x tag h.large h.simple h.budget⟩

variable [Nontrivial G] (p : Nat.Primes) (T : PrimeSet)
  (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)

theorem marked_product_cell :
    rare (fun X (φ : ↥(MarkedSpace G X)) =>
      ¬ProductCell X (reduced T (markedCoordinates p hp hG φ))) := by
  have fin : ∀ X, Finite ↥(MarkedSpace G X) := fun X => by
    have : Finite (Characters G X) := finite_characters p hp hG X
    exact Finite.of_injective _ (markedEquiv p hp hG X).injective
  exact (marked_box_ready p T hp hG).subset
    (fun _ _ h hready => h hready.product)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.BoxReady.product
#print axioms ECPoints.Conductor.HaarFinite.Tame.marked_product_cell
