import Bridge.SilentFibres

/-!
# Exact contraction under repeated silent-prime sampling

On a finite abelian group, convolution multiplies the nonuniform
coefficients of uniform/subgroup mixtures and takes the join of
their supports. Apply this to the conditional silent law, with its
possible common cubic quotient. All masses are rational.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

open scoped Classical
open Selmer Selmer.GroupLaw
namespace ECPoints.SilentThree

variable {A : Type*} [CommGroup A] [Fintype A]
    (H J : Subgroup A) (s t : ℚ)

def conv (f g : A → ℚ) (y : A) := ∑ x : A, f x * g (x⁻¹ * y)

def tv (f g : A → ℚ) : ℚ := (∑ x : A, |f x - g x|) / 2

theorem sum_conv (f g : A → ℚ) :
    ∑ y, conv f g y = (∑ x, f x) * ∑ y, g y := by
  unfold conv
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  exact congrArg (f x * ·) (Fintype.sum_equiv (Equiv.mulLeft x⁻¹) _ g (fun _ => rfl))

theorem split_sum (f : A → ℚ) {u v : ℚ}
    (hi : ∀ x ∈ H, f x = u) (ho : ∀ x ∉ H, f x = v) :
    ∑ x, f x = Nat.card H * u + ((Nat.card A : ℚ) - Nat.card H) * v := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ H)]
  have hin (x : {x // x ∈ H}) : f x.val = u := hi _ x.property
  have hout (x : {x // x ∉ H}) : f x.val = v := ho _ x.property
  simp only [hin,hout,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le _),
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]

theorem sum_on : ∑ x : A, onSubgroup H x = 1 := by
  rw [split_sum H (onSubgroup H) (u := 1/Nat.card H) (v := 0)
    (fun _ hx => ite_eq_left hx) (fun _ hx => ite_eq_right hx)]
  have hp : (Nat.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [mul_zero,add_zero,mul_one_div,div_self hp]

theorem on_product_eq (y : A) (hy : y ∈ H ⊔ J) :
    conv (onSubgroup H) (onSubgroup J) y = conv (onSubgroup H) (onSubgroup J) 1 := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Subgroup.mem_sup.mp hy
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft a)
  intro x
  change onSubgroup H x * onSubgroup J (x⁻¹ * 1) =
    onSubgroup H (a*x) * onSubgroup J ((a*x)⁻¹ * (a*b))
  rw [mul_one,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  simp only [onSubgroup,H.mul_mem_cancel_left ha,J.mul_mem_cancel_right hb]

theorem on_product_zero (y : A) (hy : y ∉ H ⊔ J) :
    conv (onSubgroup H) (onSubgroup J) y = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x ∈ H
  · have hj : x⁻¹ * y ∉ J := fun h => hy (Subgroup.mem_sup.mpr
      ⟨x,hx,x⁻¹*y,h,mul_inv_cancel_left _ _⟩)
    simp only [onSubgroup,ite_eq_right hj,mul_zero]
  · simp only [onSubgroup,ite_eq_right hx,zero_mul]

theorem conv_on :
    conv (onSubgroup H) (onSubgroup J) = onSubgroup (H ⊔ J) := by
  have he := split_sum (H ⊔ J) _ (on_product_eq H J) (on_product_zero H J)
  rw [sum_conv,sum_on,sum_on,one_mul,mul_zero,add_zero] at he
  have hpos : (Nat.card (H ⊔ J : Subgroup A) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  funext y
  change _ = if y ∈ H ⊔ J then 1 / (Nat.card (H ⊔ J : Subgroup A) : ℚ) else 0
  split
  · rename_i hy
    rw [on_product_eq H J y hy]
    exact (eq_div_iff hpos).mpr (by rw [mul_comm,← he])
  · exact on_product_zero H J _ ‹_›


theorem flat_eq : flat A = onSubgroup (⊤ : Subgroup A) := by
  funext x
  simp [flat,onSubgroup]

theorem conv_blend :
    conv (blend H s) (blend J t) = blend (H ⊔ J) (s*t) := by
  funext y
  have he : conv (blend H s) (blend J t) y =
      (1-s)*(1-t)*conv (flat A) (flat A) y +
      s*(1-t)*conv (onSubgroup H) (flat A) y +
      (1-s)*t*conv (flat A) (onSubgroup J) y +
      s*t*conv (onSubgroup H) (onSubgroup J) y := by
    simp only [conv, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold blend
    ring
  rw [he,flat_eq,conv_on,conv_on,conv_on,conv_on,top_sup_eq,sup_top_eq,top_sup_eq,
    blend,flat_eq]
  ring

theorem blend_tv (ht : 0 ≤ t) :
    tv (blend H t) (flat A) = t * (1 - (Nat.card H : ℚ) / Nat.card A) := by
  have hH : (0 : ℚ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hA : (0 : ℚ) < Nat.card A := Nat.cast_pos.mpr Nat.card_pos
  have hl : (Nat.card H : ℚ) ≤ Nat.card A :=
    Nat.cast_le.mpr (Nat.card_le_card_of_injective _ H.subtype_injective)
  have hin (x : A) (hx : x ∈ H) :
      |blend H t x - flat A x| = t * (1/Nat.card H - 1/Nat.card A) := by
    have hp : 0 ≤ t * (1/Nat.card H - 1/Nat.card A) := mul_nonneg ht
      (sub_nonneg.mpr ((div_le_div_iff₀ hA hH).mpr (by rwa [one_mul,one_mul])))
    rw [blend,onSubgroup,ite_eq_left hx,flat,
      show (1-t)*(1/(Nat.card A : ℚ))+t*(1/Nat.card H)-1/Nat.card A =
        t * (1/Nat.card H - 1/Nat.card A) from by ring,abs_of_nonneg hp]
  have hout (x : A) (hx : x ∉ H) :
      |blend H t x - flat A x| = t * (1/Nat.card A) := by
    rw [blend,onSubgroup,ite_eq_right hx,flat,
      show (1-t)*(1/(Nat.card A : ℚ))+t*0-1/Nat.card A = -(t * (1/Nat.card A)) from by ring,
      abs_neg,abs_of_nonneg (mul_nonneg ht (one_div_pos.mpr hA).le)]
  rw [tv,split_sum H _ hin hout]
  field_simp
  ring

/-- The law after n+1 independent positions. -/
def repeated (f : A → ℚ) : ℕ → A → ℚ :=
  Nat.rec (motive := fun _ => A → ℚ) f (fun _ => conv f)

theorem repeated_zero (f : A → ℚ) : repeated f 0 = f := rfl
theorem repeated_succ (f : A → ℚ) (n : ℕ) :
    repeated f (n+1) = conv f (repeated f n) := rfl

theorem repeated_blend (n : ℕ) :
    repeated (blend H t) n = blend H (t^(n+1)) := by
  induction n with
  | zero => rw [repeated_zero,pow_one]
  | succ n ih =>
    rw [repeated_succ,ih,conv_blend,sup_idem,pow_succ' t (n+1)]

theorem repeated_tv (ht : 0 ≤ t) (n : ℕ) :
    tv (repeated (blend H t) n) (flat A) =
      t^(n+1) * (1 - (Nat.card H : ℚ) / Nat.card A) := by
  rw [repeated_blend,blend_tv H _ (pow_nonneg ht _)]


omit [CommGroup A] in
/-- Translating the labels by any fixed outside contribution preserves
the discrepancy. In fact any fixed permutation does. -/
theorem relabel_tv (e : Equiv.Perm A) (f : A → ℚ) :
    tv (f ∘ e) (flat A) = tv f (flat A) := by
  unfold tv
  exact congrArg (· / 2) (Fintype.sum_equiv e _ _ (fun _ => rfl))

theorem flat_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ι → Type*) [∀ i, Fintype (B i)] (x : ∀ i, B i) :
    flat _ x = ∏ i, flat _ (x i) := by
  simp only [flat,one_div, Finset.prod_inv_distrib, Nat.cast_prod,
    Nat.card_eq_fintype_card,Fintype.card_pi]

variable {G : Type*} [Group G] [Finite G]
    (r : G →* M) (κ : G →* A) (hr : Function.Surjective r) (hκ : Function.Surjective κ)

include hr hκ in
theorem exact_repeat (n : ℕ) :
    repeated (law r κ) n = blend (N r κ) ((1/5)^(n+1)) := by
  rw [exact_law r κ hr hκ,repeated_blend]

include hr hκ in
theorem disjoint (hd : κ.ker.map r = ⊤) (n : ℕ) :
    repeated (law r κ) n = flat A := by
  rw [exact_repeat r κ hr hκ,top_iff r κ hκ hd,blend_top]

include hr hκ in
theorem cubic_tv (hd : κ.ker.map r = quotient.ker) (n : ℕ) :
    tv (repeated (law r κ) n) (flat A) = 2 / (3 * 5^(n+1)) := by
  obtain ⟨χ,hc,_,he⟩ := common_cubic r κ hr hκ hd
  have hp : (Nat.card χ.ker : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [exact_law r κ hr hκ,repeated_tv _ _ (by norm_num),he,cubic_card hc,
    Nat.cast_mul,div_pow,one_pow]
  push_cast
  field_simp
  ring

include hr hκ in
theorem discrepancy (e : Equiv.Perm A) (n : ℕ) :
    tv (repeated (law r κ) n ∘ e) (flat A) ≤ 2 / (3 * 5^(n+1)) := by
  rw [relabel_tv]
  rcases linear_choices r κ hr with h|h
  · exact (cubic_tv r κ hr hκ h n).le
  · rw [disjoint r κ hr hκ h]
    simp only [tv,sub_self,abs_zero,Finset.sum_const_zero,zero_div]
    exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))

theorem witness :
    tv (law (MonoidHom.id M) quotient) (flat (Multiplicative F)) = 2 / 15 := by
  have h : quotient.ker.map (MonoidHom.id M) = quotient.ker := Subgroup.map_id _
  have hc := cubic_tv (MonoidHom.id M) quotient (fun x => ⟨x,rfl⟩) quotient_onto h 0
  norm_num [repeated_zero] at hc ⊢
  exact hc


/-- Two different obstructions of index three already cancel exactly. -/
theorem join_distinct (hH : Nat.card A = 3 * Nat.card H)
    (hJ : Nat.card A = 3 * Nat.card J) (hne : H ≠ J) :
    H ⊔ J = ⊤ := by
  have hI : H.index = 3 := Nat.mul_left_cancel Nat.card_pos
    (H.card_mul_index.trans (hH.trans (Nat.mul_comm _ _)))
  have hd : (H ⊔ J).index ∣ 3 := hI ▸ Subgroup.index_dvd_of_le
    (show H ≤ H ⊔ J from le_sup_left)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h|h
  · exact Subgroup.index_eq_one.mp h
  have hr := Subgroup.relIndex_mul_index (show H ≤ H ⊔ J from le_sup_left)
  rw [hI,h] at hr
  have hj : J ≤ H := le_sup_right.trans
    (Subgroup.relIndex_eq_one.mp (Nat.mul_right_cancel (by decide : 0 < 3)
      (hr.trans (one_mul 3).symm)))
  have he : Nat.card H = Nat.card J :=
    Nat.mul_left_cancel (by decide : 0 < 3) (hH.symm.trans hJ)
  exact False.elim (hne (Subgroup.eq_of_le_of_card_ge hj he.le).symm)

variable {G' : Type*} [Group G'] [Finite G']
    (r' : G' →* M) (κ' : G' →* A) (hr' : Function.Surjective r') (hκ' : Function.Surjective κ')

include hr hκ hr' hκ' in
theorem distinct_laws (hne : N r κ ≠ N r' κ') :
    conv (law r κ) (law r' κ') = flat A := by
  rw [exact_law r κ hr hκ,exact_law r' κ' hr' hκ',conv_blend]
  have he : N r κ ⊔ N r' κ' = ⊤ := by
    rcases vector_choices r κ hr hκ with h|h
    · rw [h,top_sup_eq]
    rcases vector_choices r' κ' hr' hκ' with h'|h'
    · rw [h',sup_top_eq]
    exact join_distinct _ _ h h' hne
  rw [he,blend_top]

end ECPoints.SilentThree

#print axioms ECPoints.SilentThree.conv_blend
#print axioms ECPoints.SilentThree.repeated_tv
#print axioms ECPoints.SilentThree.flat_pi
#print axioms ECPoints.SilentThree.disjoint
#print axioms ECPoints.SilentThree.cubic_tv
#print axioms ECPoints.SilentThree.discrepancy
#print axioms ECPoints.SilentThree.witness
#print axioms ECPoints.SilentThree.distinct_laws
