import Bridge.HaarFiniteMatchedOnto

/-!
# Exact lift of the first-site fiber to marked extensions

Reinserting the recorded factors produces a bounded character and
retaining the inertia subgroups makes it surjective. Every possible
draw is thus a genuine marked extension, with no loss in this fiber.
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

variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet}
  {X Y : ℝ} {p : Nat.Primes} {n : ℕ}

variable (p : Nat.Primes) (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (φ : ↥(MarkedSpace G X)) {w : Nat.Primes → ℕ} {C : Subgroup G}
    (A : Box.Silent X (reduced T (markedCoordinates p hp hG φ)) w C)

theorem silent_onto (y : A.Fiber) :
    onto (redrawn T (markedCoordinates p hp hG φ) y.val) := by
  let x := reduced T (markedCoordinates p hp hG φ)
  have hm : matched X x (typeTag X x w) y.val :=
    (fits_ofSample X x (typeTag X x w) A.large A.separate A.budget y.val).mp y.property.1
  apply match_onto T _ y.val w hG A.separate hm
  rw [realize_marked]
  exact φ.val.property.2

def markFiber : A.Fiber ↪ ↥(MarkedSpace G X) where
  toFun y := (markedEquiv p hp hG X).symm
    ⟨redrawn T (markedCoordinates p hp hG φ) y.val, silent_onto p T hp hG φ A y⟩
  inj' := by
    intro y z he
    apply Subtype.ext
    apply redrawn_injective T (markedCoordinates p hp hG φ)
    exact congrArg (fun t : ↥(MarkedSpace G X) => removeMark p hp hG t) he

theorem markFiber_reads (y : A.Fiber) :
    Reads y.val (markFiber p T hp hG φ A y).val.val :=
  redrawn_reads T (markedCoordinates p hp hG φ) y.val

theorem markFiber_self :
    markFiber p T hp hG φ A ⟨_, A.self_fixed⟩ = φ := by
  apply (removeMark p hp hG).injective
  exact (redrawn_self T (markedCoordinates p hp hG φ)).trans (realize_marked p hp hG φ)

def markFiberEquiv :
    A.Fiber ≃ ↥(Set.range (markFiber p T hp hG φ A)) :=
  Equiv.ofInjective _ (markFiber p T hp hG φ A).injective

theorem markFiber_prob (P : ↥(MarkedSpace G X) → Prop) :
    prob (fun y : A.Fiber => P (markFiber p T hp hG φ A y)) =
      prob (fun ψ : ↥(Set.range (markFiber p T hp hG φ A)) => P ψ.val) :=
  prob_equiv (markFiberEquiv p T hp hG φ A) (fun ψ => P ψ.val)

end ECPoints.Conductor.HaarFinite.Tame

#print axioms ECPoints.Conductor.HaarFinite.Tame.silent_onto
#print axioms ECPoints.Conductor.HaarFinite.Tame.markFiber_reads
#print axioms ECPoints.Conductor.HaarFinite.Tame.markFiber_self
#print axioms ECPoints.Conductor.HaarFinite.Tame.markFiber_prob
