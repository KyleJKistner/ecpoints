import Bridge.PowerCellMarked

/-!
# The exact product law on a recorded cell of the original marked sample

All unrecorded choices occur, including changes of the generators.
The mark in each occupied interval is a rational prime and an element of G.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 7100

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {I : Type}
  {S : PrimeSet} {X Y : ℝ} {p : Nat.Primes} {n : ℕ}
  (code : ℕ → Nat.Primes → G → I)

variable (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a : ↥(MarkedSpace G X))


variable (same : preserves code)
    (ready : BoxReady X (reduced T (markedCoordinates p hp hG a)))

include same ready in
def productCell : (∀ i : ↥(occupied X (reduced T (markedCoordinates p hp hG a))), ↥(intervalPairs G ({p} ∪ T) X i.val ((label code X (reduced T (markedCoordinates p hp hG a))) i))) ≃ recorded code T hp hG a :=
  (sampleEquiv X (reduced T (markedCoordinates p hp hG a)) (label code X (reduced T (markedCoordinates p hp hG a))) ready.large ready.simple ready.budget).trans
    (markedCell code T hp hG a same ready.simple)

include same ready in
theorem product_law (P : ↥(MarkedSpace G X) → Prop) :
    prob (fun b : recorded code T hp hG a => P b.val) =
      prob (fun c => P ((productCell code T hp hG a same ready) c).val) :=
  (prob_equiv (productCell code T hp hG a same ready)
    (fun b : recorded code T hp hG a => P b.val)).symm

theorem test_reinsert (c : Coordinates p n G X)
    (y : Sample G ({p} ∪ T) (adjusted T c))
    (P : ∀ Y : ℝ, Sample G ({p} ∪ T) Y → Prop) :
    P _ (reduced T (reinsert T c y)) = P _ y := by
  have eq : adjusted T (reinsert T c y) = adjusted T c := by
    exact congrArg (fun b => X / (cost c.1 : ℝ) / Split.cost b)
      (Split.record_restore (X:=X / (cost c.1 : ℝ)) (Split.record T c.2) y)
  have hh : HEq (reduced T (reinsert T c y)) y :=
    Split.keep_restore (X:=X / (cost c.1 : ℝ)) (Split.record T c.2) y
  have h : (⟨_,reduced T (reinsert T c y)⟩ : Σ r, Sample G ({p} ∪ T) r) =
      ⟨_,y⟩ := Sigma.ext eq hh
  exact congrArg (fun u : Σ r, Sample G ({p} ∪ T) r => P u.1 u.2) h

include same ready in
theorem rectangle (P : ↥(occupied X (reduced T (markedCoordinates p hp hG a))) → Nat.Primes → G → Prop) :
    prob (fun b : recorded code T hp hG a =>
      ∀ i : ↥(occupied X (reduced T (markedCoordinates p hp hG a))), ∀ q ∈ Split.support (reduced T (markedCoordinates p hp hG b.val)),
        interval X i.val q → P i q (Split.value (reduced T (markedCoordinates p hp hG b.val)) q)) =
      ∏ i : ↥(occupied X (reduced T (markedCoordinates p hp hG a))), prob (fun z : ↥(intervalPairs G ({p} ∪ T) X i.val ((label code X (reduced T (markedCoordinates p hp hG a))) i)) => P i z.val.1 z.val.2) := by
  rw [← prob_equiv (markedCell code T hp hG a same ready.simple),
    ← sample_rectangle X (reduced T (markedCoordinates p hp hG a)) (label code X (reduced T (markedCoordinates p hp hG a))) ready.large ready.simple ready.budget P]
  apply congrArg prob
  funext y
  change (∀ i : ↥(occupied X (reduced T (markedCoordinates p hp hG a))), ∀ q ∈ Split.support (reduced T
      (markedCoordinates p hp hG (liftDraw code T hp hG a same ready.simple y))),
      interval X i.val q → P i q (Split.value (reduced T
      (markedCoordinates p hp hG (liftDraw code T hp hG a same ready.simple y))) q)) = (∀ i : ↥(occupied X (reduced T (markedCoordinates p hp hG a))), ∀ q ∈ Split.support y.val,
        interval X i.val q → P i q (Split.value y.val q))
  rw [recover]
  exact test_reinsert T (markedCoordinates p hp hG a) y.val (fun _ r =>
    ∀ i : ↥(occupied X (reduced T (markedCoordinates p hp hG a))), ∀ q ∈ Split.support r,
      interval X i.val q → P i q (Split.value r q))

end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.productCell
#print axioms ECPoints.Exclusion.Pair.product_law
#print axioms ECPoints.Exclusion.Pair.rectangle
