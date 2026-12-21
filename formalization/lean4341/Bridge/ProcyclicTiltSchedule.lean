import Bridge.ProcyclicTiltLabels

/-!
# Order labels and exact nominal amounts on arbitrary retained rows
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal
variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ)
    (π : G →* Sampling.Cyclic p (d+1))


variable {L I : Type} [Fintype I] (t : List (Subgroup G))

omit [Fintype G] in
theorem schedule_valid : Selmer.Drift.Valid (t.map (probability p d π)) := by
  intro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact ⟨(valid_probability p d π i).1.le,(valid_probability p d π i).2⟩

theorem minimum_sum (active : ∀ i ∈ t, i ∈ Margin.active π) :
    (t.length : ℚ) / (p.val : ℚ)^d ≤ (t.map (probability p d π)).sum := by
  induction t with
  | nil => simp
  | cons hd tl ih =>
    have g := minimum p d π (active hd (by simp))
    have h := ih (fun i he => active i (List.mem_cons_of_mem _ he))
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_div,List.map_cons,List.sum_cons]
    exact (add_le_add h g).trans_eq (add_comm _ _)

def schedule (e : L ≃ (I → (Sampling.Cyclic p (d+1)))) (C : I → Subgroup G)
    (hc : ∀ i, C i ∈ Margin.active π) (w : I → ℕ) (hw : ∀ i, w i ≤ 2)
    (c : ℕ) (t : List (Subgroup G)) : Row L where
  I := I
  M := (Sampling.Cyclic p (d+1))
  label := e
  width := w
  le := hw
  hit i := positiveLabel p d π (C i)
  θ i := probability p d π (C i)
  nonneg i := (valid_probability p d π (C i)).1.le
  freq i := frequency p d π (hc i)
  fixed := c
  t := t.map (probability p d π)
  valid := schedule_valid p d π t

theorem projected_amount (e : L ≃ (I → Sampling.Cyclic p (d+1)))
    (C : I → Subgroup G) (hc : ∀ i, C i ∈ Margin.active π)
    (w : I → ℕ) (hw : ∀ i, w i ≤ 2)
    (c : ℕ) (t : List (Subgroup G)) (j : ℕ) :
    (schedule p d π e C hc w hw c t).amount j =
      ∑ i, if w i = j then Margin.weight π (C i) else 0 := by
  change (∑ i, if w i = j then (probability p d π (C i) : ℝ) else 0) = _
  simp only [probability_eq]

theorem projected_cost (e : L ≃ (I → Sampling.Cyclic p (d+1)))
    (C : I → Subgroup G) (hc : ∀ i, C i ∈ Margin.active π)
    (w : I → ℕ) (hw : ∀ i, w i ≤ 2)
    (c : ℕ) (t : List (Subgroup G)) (z : L) :
    (schedule p d π e C hc w hw c t).cost z =
      base^(c + ∑ i, if positiveLabel p d π (C i) (e z i) then w i else 0) := rfl

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.schedule_valid
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.minimum_sum
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.schedule
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.projected_amount
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.projected_cost
