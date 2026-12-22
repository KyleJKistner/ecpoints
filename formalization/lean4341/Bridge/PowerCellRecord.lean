import Bridge.HaarFiniteMarkedRedraw
import Bridge.HaarFiniteProductCell
import Bridge.PowerPairRedraw

/-!
# The reduced data of a pair of marked samples

A user-specified code records what should be held fixed at each
occupied interval. All exterior labels are held fixed as well.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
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

def entry (X : ℝ) (x : Sample G S Y) (i : ↥(occupied X x)) : I :=
  code i.val (occupant X x i) (Split.value x (occupant X x i))

def label (X : ℝ) (x : Sample G S Y)
    (i : ↥(occupied X x)) (q : Nat.Primes) (u : G) : Prop :=
  code i.val q u = entry code X x i

def recordData (X : ℝ) (x : Sample G S Y) :
    PrimeSet × (Nat.Primes → G) × Finset ℕ × Prop × (ℕ → Option I) :=
  (outside X x,fun q => if q ∈ outside X x then Split.value x q else 1,
    occupied X x,noCollision X x,
    fun i => if h : i ∈ occupied X x then some (entry code X x ⟨i,h⟩) else none)

variable (X : ℝ) (x y : Sample G S Y)

theorem recordData_iff (hx : noCollision X x) :
    recordData code X y = recordData code X x ↔ matched X x (label code X x) y := by
  simp only [recordData,Prod.mk.injEq]
  constructor
  · rintro ⟨e,ev,eo,eh,ek⟩
    have hy : noCollision X y := eh.symm ▸ hx
    refine ⟨e,?_,eo,hy,?_⟩
    · intro q hq
      simpa only [e,ite_eq_left hq] using congrFun ev q
    · intro i q hq hi
      have hj : i.val ∈ occupied X y := by rw [eo]; exact i.property
      have h : entry code X y ⟨i.val,hj⟩ = entry code X x i := by
        have hf := congrFun ek i.val
        simpa only [dite_eq_left hj,dite_eq_left i.property,Option.some.injEq] using hf
      unfold entry at h
      rw [occupant_eq X y hy ⟨i.val,hj⟩ hq hi] at h
      exact h
  · rintro ⟨e,ev,eo,hy,ek⟩
    refine ⟨e,?_,eo,propext (iff_of_true hy hx),?_⟩
    · funext q
      by_cases hq : q ∈ outside X x
      · simp [e,hq,ev q hq]
      · simp [e,hq]
    · funext i
      by_cases hi : i ∈ occupied X x
      · have hj : i ∈ occupied X y := by rw [eo]; exact hi
        rw [dite_eq_left hj,dite_eq_left hi]
        obtain ⟨hs,hh⟩ := occupant_spec X y ⟨i,hj⟩
        exact congrArg some (ek ⟨i,hi⟩ _ hs hh)
      · have hj : i ∉ occupied X y := by rw [eo]; exact hi
        simp [hj,hi]

end ECPoints.Exclusion.Pair
#print axioms ECPoints.Exclusion.Pair.recordData_iff
