import Bridge.PowerLocalBoxLaw

/-!
# Conditional probability on the original conductor sample

Express the uniform law on a box as a ratio of probabilities on the
ambient sample, with zero for an empty conditioning event.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6000
namespace ECPoints.PowerLocal.Box
open ECPoints.Conductor ECPoints.Conductor.HaarFinite.Tame Conditioning
open scoped Classical

theorem prob_ratio {A : Type*} [Finite A] (F R : A → Prop) :
    prob (fun x => F x ∧ R x) / prob F = prob (fun x : Subtype F => R x.val) := by
  unfold prob
  rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter F R)]
  cases isEmpty_or_nonempty A with
  | inl h => simp
  | inr h => exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') _ _

namespace Data
variable {G : Type} [CommGroup G] [Fintype G] {S : PrimeSet} {Y : ℝ}
  {ι : Type} [Fintype ι] (D : Data G S Y ι) (P : ι → Nat.Primes → G → Prop)

theorem conditional (R : Sample G S Y → Prop) :
    prob (fun x => D.Fits x ∧ R x) / prob D.Fits =
      prob (fun c : D.Config => R (D.build c)) := by
  rw [prob_ratio, ← prob_equiv D.equiv]
  rfl

theorem rectangle_ratio :
    prob (fun x => D.Fits x ∧ D.Test P x) / prob D.Fits =
      ∏ i, prob (fun z : ↥(D.pairs i) => P i z.val.1 z.val.2) :=
  (prob_ratio D.Fits (D.Test P)).trans (D.rectangle P)

theorem rectangle_restrict_ratio (Q : ι → Nat.Primes → G → Prop) :
    prob (fun x => (D.Fits x ∧ D.Test P x) ∧ D.Test Q x) /
      prob (fun x => D.Fits x ∧ D.Test P x) =
      ∏ i, prob (fun z : ↥((D.pairs i).filter fun t => P i t.1 t.2) =>
        Q i z.val.1 z.val.2) :=
  (prob_ratio (fun x => D.Fits x ∧ D.Test P x) (D.Test Q)).trans (D.rectangle_restrict P Q)

end Data
end ECPoints.PowerLocal.Box
