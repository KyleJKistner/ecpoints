import Bridge.ConductorConditionalTV

/-! Pushforward of counting mass under a reading, before and after a width cut. -/
noncomputable section
namespace ECPoints.Conductor
open scoped Classical
variable {Ω ι : Type*} (W : Ω → Prop) (f : Ω → ι)

def restrictedMass (v : ι) : ℝ :=
  (Nat.card {x : Ω // W x ∧ f x = v} : ℝ) / Nat.card Ω

theorem restrictedMass_nonneg (v : ι) : 0 ≤ restrictedMass W f v := by
  unfold restrictedMass
  positivity

theorem restrictedMass_fiber (v : ι) :
    restrictedMass W f v =
      (Nat.card {x : {x : Ω // W x} // f x.val = v} : ℝ) / Nat.card Ω := by
  rw [restrictedMass, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter W (fun x => f x = v))]

variable [Finite Ω] [Fintype ι]

theorem restrictedMass_sum : ∑ w, restrictedMass W f w =
    (Nat.card {x : Ω // W x} : ℝ) / Nat.card Ω := by
  simp only [restrictedMass_fiber, ← Finset.sum_div, ← Nat.cast_sum]
  congr 2
  let _ := Fintype.ofFinite Ω
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sigma] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv (fun x : {x : Ω // W x} => f x.val))

theorem restrictedMass_normalize (v : ι) :
    restrictedMass W f v / (∑ w, restrictedMass W f w) =
      (Nat.card {x : {x : Ω // W x} // f x.val = v} : ℝ) / Nat.card {x : Ω // W x} := by
  rw [restrictedMass_sum, restrictedMass_fiber]
  cases isEmpty_or_nonempty Ω with
  | inl h => simp
  | inr h =>
    have hn : (Nat.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact div_div_div_cancel_right₀ hn _ _

end ECPoints.Conductor
#print axioms ECPoints.Conductor.restrictedMass_normalize
