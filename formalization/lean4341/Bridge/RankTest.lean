import Bridge.SelmerCount

/-!
# An exact rank threshold using consecutive Selmer levels

At finite height there are two obstruction groups. An explicit size test
or the absence of full-length directions removes both. A field-dependent
starting level suffices for simultaneous comparisons with that field.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace ECPoints.Count
open SAV SAV.AbVar Profile Filter

section Width
variable (G : Type*) [AddCommGroup G] [Finite G] (p : ℕ) [hp : Fact p.Prime] (i : ℕ)

omit [Finite G] in
theorem no_long (h : ∀ x : G, addOrderOf x ≠ p^(i+1)) :
    width G p i = 1 := by
  have bot : U G p i = ⊥ := by
    apply le_bot_iff.mp
    rintro _ ⟨x,rfl⟩
    change p^i • (x : G) = 0
    by_contra ne
    exact h x ((exact_iff G p i hp.out x).mpr ⟨x.property,ne⟩)
  unfold width
  rw [bot]
  simp

theorem size_bound (h : Nat.card G < p^(i+1)) : width G p i = 1 := by
  apply no_long
  intro x hx
  rw [← hx] at h
  exact (not_le.mpr h) addOrderOf_le_card

omit hp in
theorem lower : 1 ≤ width G p i := Nat.card_pos

end Width

section Field
variable {k : Type} [Field k] [CharZero k] (A : AbVar k)
  (K : Type) [Field K] [Algebra k K] [NumberField K]
  [Module.Finite ℤ (A.Point K)] [Finite (A.Sha K)]
  (p : ℕ) [hp : Fact p.Prime]

def cap := max (Nat.card (tors A K)) (Nat.card (A.Sha K))

theorem floor_step (i : ℕ) : p^rk A K ≤ step A K p i := by
  let := FG.finite (A.Point K)
  rw [step_formula]
  exact (Nat.le_mul_of_pos_right _ (lower (tors A K) p i)).trans
    (Nat.le_mul_of_pos_right _ (lower (A.Sha K) p i))

theorem stabilized (i : ℕ) (h : cap A K < p^(i+1)) :
    step A K p i = p^rk A K := by
  let := FG.finite (A.Point K)
  rw [step_formula,size_bound _ _ _ (max_lt_iff.mp h).1, size_bound _ _ _ (max_lt_iff.mp h).2,
    mul_one,mul_one]

theorem stable_after (i : ℕ) (h : cap A K ≤ i) :
    step A K p i = p^rk A K := by
  apply stabilized
  exact (h.trans_lt Nat.lt_two_pow_self).trans_le
    ((Nat.pow_le_pow_left hp.out.two_le i).trans
      (Nat.pow_le_pow_right hp.out.pos (Nat.le_succ i)))

end Field

section Relative
variable {k : Type} [Field k] [CharZero k] (A : AbVar k)
  (K L : Type) [Field K] [Algebra k K] [NumberField K]
  [Field L] [Algebra k L] [NumberField L]
  [Module.Finite ℤ (A.Point K)] [Finite (A.Sha K)]
  [Module.Finite ℤ (A.Point L)] [Finite (A.Sha L)]
  (p : ℕ) [hp : Fact p.Prime] (m : ℕ)

theorem at_levels (i j : ℕ)
    (hK : cap A K < p^(i+1)) (hL : cap A L < p^(j+1)) :
    rk A K + m ≤ rk A L ↔ p^m * step A K p i ≤ step A L p j := by
  rw [stabilized _ _ _ _ hK, stabilized _ _ _ _ hL,
    mul_comm,← pow_add,pow_le_pow_iff_right₀ hp.out.one_lt]

theorem all_levels (i : ℕ) (hK : cap A K < p^(i+1)) :
    rk A K + m ≤ rk A L ↔ ∀ j, p^m * step A K p i ≤ step A L p j := by
  rw [stabilized _ _ _ _ hK,mul_comm,← pow_add]
  constructor
  · intro h j
    exact (Nat.pow_le_pow_right hp.out.pos h).trans (floor_step A L p j)
  · intro h
    have H := h (cap A L)
    rw [stable_after A L p _ le_rfl,pow_le_pow_iff_right₀ hp.out.one_lt] at H
    exact H

theorem eventual :
    ∀ᶠ i in atTop, (rk A K + m ≤ rk A L ↔ p^m * step A K p i ≤ step A L p i) := by
  filter_upwards [eventually_ge_atTop (cap A K),eventually_ge_atTop (cap A L)] with i hK hL
  rw [stable_after _ _ _ i hK,stable_after _ _ _ i hL,mul_comm,← pow_add,
    pow_le_pow_iff_right₀ hp.out.one_lt]

end Relative
end ECPoints.Count
#print axioms ECPoints.Count.stabilized
#print axioms ECPoints.Count.all_levels
#print axioms ECPoints.Count.eventual
