import Bridge.PowerCellExterior

/-!
# Exact marked cells under any recording that retains the inertia subgroup

Surjectivity is preserved on the entire cell, including all alternative
generators of the recorded cyclic group. The record also remembers
the wild character, excluded small primes and exterior labels.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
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



def preserves : Prop :=
  ∀ i q u q' u', code i q u = code i q' u' → Subgroup.zpowers u = Subgroup.zpowers u'

def tag := key code T (markedCoordinates p hp hG a)

variable (same : preserves code) (hn : noCollision X (reduced T (markedCoordinates p hp hG a)))

include same hn in
theorem surjective (y : Subtype (matched X (reduced T (markedCoordinates p hp hG a)) (label code X (reduced T (markedCoordinates p hp hG a))))) :
    onto (redrawn T (markedCoordinates p hp hG a) y.val) := by
  have lift : matched X (reduced T (markedCoordinates p hp hG a)) (typeTag X (reduced T (markedCoordinates p hp hG a)) (fun _ => 0)) y.val := by
    obtain ⟨e,ev,eo,hy,ek⟩ := y.property
    exact ⟨e,ev,eo,hy,fun i q hq hi => ⟨rfl,same i.val q _ _ _ (ek i q hq hi)⟩⟩
  have ha : onto (realize (markedCoordinates p hp hG a)) := by
    rw [realize_marked]
    exact a.val.property.2
  exact @match_onto G _ _ X p (Tame.level p hG) T (markedCoordinates p hp hG a) y.val (fun _ => 0) hG hn lift ha

def liftDraw (same : preserves code) (hn : noCollision X (reduced T (markedCoordinates p hp hG a)))
    (y : Subtype (matched X (reduced T (markedCoordinates p hp hG a)) (label code X (reduced T (markedCoordinates p hp hG a))))) : ↥(MarkedSpace G X) :=
  (markedEquiv p hp hG X).symm
    ⟨redrawn T (markedCoordinates p hp hG a) y.val, surjective code T hp hG a same hn y⟩

theorem recover (y : Subtype (matched X (reduced T (markedCoordinates p hp hG a)) (label code X (reduced T (markedCoordinates p hp hG a))))) :
    markedCoordinates p hp hG (liftDraw code T hp hG a same hn y) =
      reinsert T (markedCoordinates p hp hG a) y.val :=
  (allEquiv p hp hG X).symm_apply_apply _

abbrev recorded := {b : ↥(MarkedSpace G X) // tag code T hp hG b = tag code T hp hG a}

def lifted (same : preserves code) (hn : noCollision X (reduced T (markedCoordinates p hp hG a)))
    (y : Subtype (matched X (reduced T (markedCoordinates p hp hG a)) (label code X (reduced T (markedCoordinates p hp hG a))))) :
    recorded code T hp hG a := by
  refine ⟨liftDraw code T hp hG a same hn y,?_⟩
  unfold tag
  rw [recover]
  exact (key_iff code T (markedCoordinates p hp hG a) _ hn).mpr ⟨y.val,y.property,rfl⟩

def markedCell (same : preserves code) (hn : noCollision X (reduced T (markedCoordinates p hp hG a))) :
    Subtype (matched X (reduced T (markedCoordinates p hp hG a)) (label code X (reduced T (markedCoordinates p hp hG a)))) ≃ recorded code T hp hG a := by
  apply Equiv.ofBijective (lifted code T hp hG a same hn)
  constructor
  · intro y z he
    exact Subtype.ext (redrawn_injective T (markedCoordinates p hp hG a)
      (congrArg (fun b : recorded code T hp hG a => removeMark p hp hG b.val) he))
  · intro b
    obtain ⟨y,hy,h⟩ := (key_iff code T (markedCoordinates p hp hG a) (markedCoordinates p hp hG b.val) hn).mp b.property
    refine ⟨⟨y,hy⟩,Subtype.ext ?_⟩
    apply (removeMark p hp hG).injective
    exact (congrArg realize h).trans (realize_marked p hp hG b.val)

end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.markedCell
