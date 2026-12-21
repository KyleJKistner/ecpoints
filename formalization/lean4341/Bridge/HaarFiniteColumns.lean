import Bridge.HaarFiniteRows

/-!
# Independent columns and strict phase contraction

After taking the alternating difference over j duplicated rows, the character
only sees the prescribed leading terms. The transposed bit array has independent
uniform columns. A column takes the products zero and one with positive mass,
which gives a strictly contracting factor whenever the prescribed phase is nontrivial.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

namespace ECPoints.Conductor.HaarFinite

open Filter
open scoped BigOperators Classical

variable {T : Type*} [AddCommGroup T] [Finite T] {j l : ℕ}

/-- Fair switches in j rows with l active columns. -/
abbrev BitRows (j l : ℕ) := Fin j → Fin l → Bool

/-- The two copies of every bit in one column. -/
abbrev BitColumn (j : ℕ) := Fin j → Bool × Bool

/-- Transpose the paired rows into independent columns. -/
def columns (j l : ℕ) :
    (Fin j → (Fin l → Bool) × (Fin l → Bool)) ≃ (Fin l → BitColumn j) where
  toFun z h i := ((z i).1 h, (z i).2 h)
  invFun z i := (fun h => (z h i).1, fun h => (z h i).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Signed product of the fair-bit differences in one column. -/
def bitProduct (z : BitColumn j) : ℤ :=
  ∏ i, ((z i).1.toInt - (z i).2.toInt)

/-- Norm of the characteristic average of one column. -/
def rho (j : ℕ) (ψ : AddChar T ℂ) (v : T) : ℝ :=
  ‖𝔼 z : BitColumn j, ψ (bitProduct z • v)‖

private theorem re_char_lt (ψ : AddChar T ℂ) {v : T} (hv : ψ v ≠ 1) :
    (ψ v).re < 1 := by
  refine lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq (ψ.norm_apply _)) ?_
  intro h
  have hi : (ψ v).im = 0 := Complex.abs_re_eq_norm.mp (by rw [h, abs_one, ψ.norm_apply])
  exact hv (Complex.ext h hi)

/-- Strict phase contraction follows from the two explicit column choices. -/
theorem rho_lt_one (hj : 0 < j) (ψ : AddChar T ℂ) {v : T} (hv : ψ v ≠ 1) :
    rho j ψ v < 1 := by
  let a : BitColumn j := fun _ => (true, false)
  let b : BitColumn j := fun _ => (false, false)
  let g (z : BitColumn j) := bitProduct z • v
  have ha : g a = v := by simp [g, bitProduct, a]
  have hb : g b = 0 := by
    have h : bitProduct b = 0 := Finset.prod_eq_zero
      (Finset.mem_univ (⟨0, hj⟩ : Fin j)) (by simp [b])
    simp [g, h]
  have hpair : (rho j ψ v) ^ 2 =
      𝔼 z : BitColumn j × BitColumn j, (ψ (g z.1 - g z.2)).re := by
    have he := congrArg Complex.re (mean_char_sub ψ g)
    simp only [Fintype.expect_eq_sum_div_card, Complex.div_natCast_re, Complex.re_sum,
      Complex.ofReal_re] at he
    rw [Fintype.expect_eq_sum_div_card, rho, Fintype.expect_eq_sum_div_card]
    exact he.symm
  apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
  rw [hpair, one_pow]
  refine Finset.expect_lt (fun z _ => (Complex.re_le_norm _).trans_eq (ψ.norm_apply _))
    ⟨(a, b), Finset.mem_univ _, ?_⟩
  simpa only [ha, hb, sub_zero] using re_char_lt ψ hv

omit [Finite T] in
private theorem char_sum {ι : Type*} (ψ : AddChar T ℂ) (s : Finset ι) (f : ι → T) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- Equality only after applying the character is sufficient. Higher-order
terms killed by the character need not be zero in the matrix group. -/
def ColumnIdentity (j l : ℕ) (ψ : AddChar T ℂ) (v : T) (f : BitRows j l → T) : Prop :=
  ∀ z, ψ (rowDiff j f z) = ψ (∑ h, bitProduct (columns j l z h) • v)

omit [Finite T] in
/-- Exact factorization of the differenced character average. -/
theorem column_factor (ψ : AddChar T ℂ) (v : T) (f : BitRows j l → T)
    (h : ColumnIdentity j l ψ v f) :
    ‖𝔼 z, ψ (rowDiff j f z)‖ = rho j ψ v ^ l := by
  unfold rho
  rw [← norm_pow, Finset.expect_pow, Fintype.piFinset_univ]
  congr 1
  refine Fintype.expect_equiv (columns j l) _ _ fun z => ?_
  rw [h z, char_sum]

/-- Repeated Cauchy–Schwarz followed by independent-column factorization. -/
theorem columns_bound (ψ : AddChar T ℂ) (v : T) (f : BitRows j l → T)
    (h : ColumnIdentity j l ψ v f) :
    ‖𝔼 x, ψ (f x)‖ ^ (2 ^ j) ≤ rho j ψ v ^ l :=
  (repeated_cs ψ f).trans_eq (column_factor ψ v f h)

/-- For all sufficiently many columns the character mean is small,
uniformly over every array having the given difference identity. -/
theorem columns_eventually_small (hj : 0 < j) (ψ : AddChar T ℂ) {v : T} (hv : ψ v ≠ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℕ in atTop, ∀ f : BitRows j l → T, ColumnIdentity j l ψ v f →
      ‖𝔼 x, ψ (f x)‖ < ε := by
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ rho j ψ v from norm_nonneg _) (rho_lt_one hj ψ hv)
  filter_upwards [hs.eventually_lt_const (pow_pos hε (2 ^ j))] with l hl
  intro f h
  exact lt_of_pow_lt_pow_left₀ (2 ^ j) hε.le ((columns_bound ψ v f h).trans_lt hl)

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.rho_lt_one
#print axioms ECPoints.Conductor.HaarFinite.column_factor
#print axioms ECPoints.Conductor.HaarFinite.columns_bound
#print axioms ECPoints.Conductor.HaarFinite.columns_eventually_small
