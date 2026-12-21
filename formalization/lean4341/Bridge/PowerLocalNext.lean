import Bridge.PowerLocalPrefix

/-!
# The step at the current prime

Given the records on the fixed places, the known earlier factors,
the new prime and its degree, even the next Selmer space is determined
before the factor at the current prime is revealed.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4200
namespace ECPoints.PowerLocal.Schedule
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Global.NorthBridge
open scoped Classical ECPoints.Tate

variable {p : Nat.Primes} {d : ℕ} {α β : North.GQ →* Multiplicative (ZMod (p.val^(d+1)))}
  {ι : Type} [Fintype ι] [LinearOrder ι] (S : Schedule p d α ι) (U : Schedule p d β ι)
  {E : WeierstrassCurve ℚ} [E.IsElliptic] {B : Set Nat.Primes}
  (sel : S.Selection E B) (sel' : U.Selection E B) (odd : 3 ≤ p.val) (i : ι)

theorem remaining_step :
    S.remaining (Set.Iio i) = insert (S.place i) (S.remaining (Set.Iic i)) := by
  ext q
  constructor
  · rintro ⟨j,hj,rfl⟩
    have h : i ≤ j := le_of_not_gt hj
    rcases h.eq_or_lt with e|lt
    · exact Or.inl (congrArg S.place e.symm)
    · exact Or.inr ⟨j,not_le_of_gt lt,rfl⟩
  · rintro (rfl|⟨j,hj,rfl⟩)
    · exact ⟨i,lt_irrefl i,rfl⟩
    · exact ⟨j,fun h => hj (le_of_lt h),rfl⟩

theorem successes_step :
    S.successes (Set.Iic i) = if S.decision i
      then insert (S.place i) (S.successes (Set.Iio i)) else S.successes (Set.Iio i) := by
  have h : S.successes (Set.Iic i) =
      {q | q = S.place i ∧ S.decision i} ∪ S.successes (Set.Iio i) := by
    ext q
    constructor
    · rintro ⟨j,⟨hj,h⟩,rfl⟩
      rcases (show j ≤ i from hj).eq_or_lt with rfl|lt
      · exact Or.inl ⟨rfl,h⟩
      · exact Or.inr ⟨j,⟨lt,h⟩,rfl⟩
    · rintro (⟨rfl,h⟩|⟨j,⟨hj,h⟩,rfl⟩)
      · exact ⟨i,⟨le_rfl,h⟩,rfl⟩
      · exact ⟨j,⟨le_of_lt hj,h⟩,rfl⟩
  rw [h]
  by_cases hd : S.decision i <;> ext q <;> simp [hd]

include sel odd in
theorem history_after (γ : ∀ v ∈ B, GLoc v →* Multiplicative (ZMod (p.val^(d+1))))
    (agree : ∀ v (h : v ∈ B), γ v h = α.comp (North.loc v)) :
    stage E p d α (S.remaining (Set.Iic i)) =
      history E p d B γ (if S.decision i then insert (S.place i) (S.successes (Set.Iio i))
        else S.successes (Set.Iio i)) := by
  rw [← S.history_stage sel odd γ agree,S.successes_step]

include sel odd in
theorem unchanged (h : ¬ S.decision i) :
    stage E p d α (S.remaining (Set.Iio i)) = stage E p d α (S.remaining (Set.Iic i)) := by
  let γ := fun (q : Nat.Primes) (_ : q ∈ B) => α.comp (North.loc q)
  rw [S.history_after sel odd i γ (fun _ _ => rfl),ite_eq_right h,
    S.history_stage sel odd γ (fun _ _ => rfl)]

include sel sel' odd in
theorem same_step (seed : S.seed = U.seed) (factors : ∀ j < i, S.factor j = U.factor j)
    (place : S.place i = U.place i) (degree : S.degree i = U.degree i)
    (records : ∀ q ∈ B, S.evaluation q = U.evaluation q) :
    stage E p d α (S.remaining (Set.Iio i)) = stage E p d β (U.remaining (Set.Iio i)) ∧
    stage E p d α (S.remaining (Set.Iic i)) = stage E p d β (U.remaining (Set.Iic i)) := by
  refine ⟨S.same_stage U sel sel' odd seed (isLowerSet_Iio i) factors records,?_⟩
  let γ := fun (q : Nat.Primes) (_ : q ∈ B) => α.comp (North.loc q)
  have agrees (q) (h : q ∈ B) : γ q h = β.comp (North.loc q) :=
    S.local_fixed U sel sel' seed h (records q h)
  rw [S.history_after sel odd i γ (fun _ _ => rfl),U.history_after sel' odd i γ agrees,
    S.same_successes U sel seed (isLowerSet_Iio i) factors,place,
    propext (S.same_decision U seed i factors place degree)]

end ECPoints.PowerLocal.Schedule

#print axioms ECPoints.PowerLocal.Schedule.remaining_step
#print axioms ECPoints.PowerLocal.Schedule.history_after
#print axioms ECPoints.PowerLocal.Schedule.unchanged
#print axioms ECPoints.PowerLocal.Schedule.same_step
