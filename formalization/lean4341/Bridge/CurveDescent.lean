import Bridge.CurveTower

/-!
# Prime-to-p subfields of the recording extension

If F/M has p-power degree and M is Galois over the rationals, every
subfield L of F of degree prime to p over a common base K lies in M.
Only M needs to be Galois. Apply this to the actual recording field and
to any further extension of p-power degree. For a fixed finite range of
cyclotomic levels, only finitely many quadratic fields can intervene.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

namespace ECPoints.Curve.Record
open OAI.NumberTheory.RankCircuits.XL North Reef
open Filter Module IntermediateField
open scoped Topology

section Indices
open Subgroup

/-- A normal subgroup acts with orbits of equal size in a transitive
coset action. This index formulation also allows infinite ambient groups. -/
theorem relative_dvd {G : Type*} [Group G] (H D J : Subgroup G) [D.Normal]
    (hH : H ≤ J) (hD : D ≤ J) (hd : 0 < D.index) :
    H.relIndex D ∣ H.relIndex J := by
  have h₁ := relIndex_inf_mul_relIndex H D (H ⊔ D)
  rw [inf_of_le_left le_sup_right, relIndex_sup_right] at h₁
  have h₂ := relIndex_inf_mul_relIndex D H (H ⊔ D)
  rw [inf_of_le_left le_sup_left, inf_comm D H, mul_comm] at h₂
  have h := Nat.mul_right_cancel (Nat.pos_of_dvd_of_pos
    (relIndex_dvd_index_of_normal D H) hd) (h₁.trans h₂.symm)
  rw [h]
  exact dvd_of_mul_right_eq _ (relIndex_mul_relIndex H (H ⊔ D) J le_sup_left
    (sup_le hH hD))

variable {K L M F : IntermediateField ℚ QB}

/-- For subfields in one algebraic closure the relative degree is the
relative index of their fixing subgroups. -/
theorem relative_index [FiniteDimensional ℚ K] (h : K ≤ L) :
    relativeFinrank h = L.fixingSubgroup.relIndex K.fixingSubgroup := by
  apply Nat.mul_left_cancel (finrank_pos (R := ℚ) (M := K))
  rw [over_mul, finrank_eq_fixingSubgroup_index QB L, finrank_eq_fixingSubgroup_index QB K,
    mul_comm, relIndex_mul_index (fixingSubgroup_antitone h)]

/-- No normality of L or F is needed. -/
theorem coprime_subfield [FiniteDimensional ℚ K] [FiniteDimensional ℚ M] [IsGalois ℚ M]
    (hKM : K ≤ M) (hMF : M ≤ F) (hKL : K ≤ L) (hLF : L ≤ F)
    (hc : (relativeFinrank hKL).Coprime (relativeFinrank hMF)) :
    L ≤ M := by
  have hD : M.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois M).mpr inferInstance
  have hd : 0 < M.fixingSubgroup.index := by
    rw [← finrank_eq_fixingSubgroup_index]
    exact finrank_pos
  rw [relative_index, relative_index] at hc
  have hv := relative_dvd L.fixingSubgroup M.fixingSubgroup K.fixingSubgroup
    (fixingSubgroup_antitone hKL) (fixingSubgroup_antitone hKM) hd
  have hw := relIndex_dvd_of_le_left M.fixingSubgroup (fixingSubgroup_antitone hLF)
  have he := relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes hc hv hw)
  rw [← InfiniteGalois.fixedField_fixingSubgroup M]
  exact (IntermediateField.le_iff_le _ _).mpr he

theorem prime_to_p_subfield (p : Nat.Primes)
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ M] [IsGalois ℚ M]
    (hKM : K ≤ M) (hMF : M ≤ F) (hKL : K ≤ L) (hLF : L ≤ F)
    (hp : ∃ r : ℕ, relativeFinrank hMF = p.val ^ r)
    (hd : ¬ p.val ∣ relativeFinrank hKL) : L ≤ M := by
  obtain ⟨r,hr⟩ := hp
  apply coprime_subfield hKM hMF hKL hLF
  rw [hr]
  exact ((p.property.coprime_iff_not_dvd.mpr hd).pow_left r).symm

theorem finite_below (M : IntermediateField ℚ QB) [FiniteDimensional ℚ M] [IsGalois ℚ M] :
    (Set.Iic M).Finite := by
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective
    (fun L : Set.Iic M => (IntermediateField.restrict (show L.val ≤ M from L.property)).fixingSubgroup)
  intro L L' he
  have h := congrArg fixedField he
  rw [InfiniteGalois.fixedField_fixingSubgroup, InfiniteGalois.fixedField_fixingSubgroup] at h
  have h' := congrArg IntermediateField.lift h
  rw [lift_restrict,lift_restrict] at h'
  exact Subtype.ext h'

end Indices

section Quotients

/-- Every homomorphism from the upper group to a group of order prime to
p factors through the lower quotient. The target need not be abelian. -/
theorem descend_hom {G D C : Type*} [Group G] [Group D] [Group C]
    (p : Nat.Primes) (f : G →* D) (hf : Function.Surjective f)
    (hk : IsPGroup p.val f.ker) (χ : G →* C) (hc : ¬ p.val ∣ Nat.card C) :
    ∃ ψ : D →* C, ψ.comp f = χ := by
  have h : f.ker ≤ χ.ker := by
    intro g hg
    obtain ⟨r,hr⟩ := hk ⟨g,hg⟩
    have hpow : g ^ (p.val ^ r) = 1 := congrArg Subtype.val hr
    have hx : χ g ^ (p.val ^ r) = 1 := by rw [← map_pow,hpow,map_one]
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes ((p.property.coprime_iff_not_dvd.mpr hc).pow_left r)
        (orderOf_dvd_of_pow_eq_one hx) (orderOf_dvd_natCard _)))
  let e := MonoidHom.liftOfSurjective (G₃ := C) f hf
  exact ⟨e ⟨χ,h⟩,congrArg Subtype.val (e.symm_apply_apply ⟨χ,h⟩)⟩

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A ι : Type*} [CommGroup A] (χ : GQ →* A) (z : ι → Cycle E p)

theorem base_onto : Function.Surjective (base E p χ z) := by
  intro j
  obtain ⟨g,rfl⟩ := (joint E p χ).rangeRestrict_surjective j
  exact ⟨π E p χ z g,rfl⟩

/-- On the kernel over the joint image the recorded tuple is additive. -/
def kernelTuple :
    (base E p χ z).ker →* Multiplicative (ι → Leaf p) where
  toFun u := Multiplicative.ofAdd (tuple E p χ z u.val)
  map_one' := by
    change Multiplicative.ofAdd (tuple E p χ z 1) = 1
    rw [← map_one (π E p χ z), tuple_π, values_one]
    rfl
  map_mul' u v := by
    obtain ⟨g,hg⟩ := onto E p χ z u.val
    obtain ⟨t,ht⟩ := onto E p χ z v.val
    have hb : (joint E p χ).rangeRestrict g = 1 := by
      rw [← base_π E p χ z,hg,MonoidHom.mem_ker.mp u.property]
    have he : residual E p g = 1 :=
      congrArg Units.val (congrArg Prod.fst (congrArg Subtype.val hb))
    apply Multiplicative.toAdd.injective
    change tuple E p χ z (u.val * v.val) = tuple E p χ z u.val + tuple E p χ z v.val
    rw [← hg,← ht,← map_mul,tuple_π,tuple_π,tuple_π]
    funext i
    rw [values_mul,he,Module.End.one_apply,Pi.add_apply]

theorem kernelTuple_injective : Function.Injective (kernelTuple E p χ z) := by
  intro u v h
  have hv : tuple E p χ z u.val = tuple E p χ z v.val := congrArg Multiplicative.toAdd h
  exact Subtype.ext (injection E p χ z (Prod.ext
    ((MonoidHom.mem_ker.mp u.property).trans (MonoidHom.mem_ker.mp v.property).symm) hv))

/-- The kernel is elementary abelian, even for a dependent family. -/
theorem kernel_pgroup : IsPGroup p.val (base E p χ z).ker := by
  apply IsPGroup.of_injective _ (kernelTuple E p χ z) (kernelTuple_injective E p χ z)
  intro v
  refine ⟨1, Multiplicative.toAdd.injective ?_⟩
  rw [pow_one, toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_self, zero_smul]
  rfl

theorem quotient_descends {C : Type*} [Group C] (ψ : Q E p χ z →* C)
    (hd : ¬ p.val ∣ Nat.card C) :
    ∃ θ : (joint E p χ).range →* C, θ.comp (base E p χ z) = ψ :=
  descend_hom p _ (base_onto E p χ z) (kernel_pgroup E p χ z) ψ hd

variable [Fintype ι]

theorem kernel_power : ∃ m : ℕ, Nat.card (base E p χ z).ker = p.val ^ m := by
  let _ := Finite.of_injective _ (kernelTuple_injective E p χ z)
  exact IsPGroup.iff_card.mp (kernel_pgroup E p χ z)

theorem field_power (hχ : IsLocallyConstant χ) :
    ∃ m : ℕ, relativeFinrank (joint_le E p χ z hχ) = p.val ^ m := by
  obtain ⟨m,hm⟩ := kernel_power E p χ z
  have hj := joint_lc E p χ hχ
  let _ := (cut_galois _ hj).1
  refine ⟨m,Nat.mul_left_cancel (finrank_pos (R := ℚ) (M := cut (joint E p χ))) ?_⟩
  rw [over_mul,field_degree E p χ z hχ,cut_degree _ hj,
    ← (base E p χ z).ker.card_mul_index,Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (base_onto E p χ z),Subgroup.card_top,hm,mul_comm]

end Quotients

section Fields

variable {K M F T : IntermediateField ℚ QB}

theorem relative_mul [FiniteDimensional ℚ K] (hKM : K ≤ M) (hMF : M ≤ F) :
    relativeFinrank (hKM.trans hMF) = relativeFinrank hKM * relativeFinrank hMF := by
  apply Nat.mul_left_cancel (finrank_pos (R := ℚ) (M := K))
  rw [over_mul,← mul_assoc,over_mul,over_mul]

theorem power_trans [FiniteDimensional ℚ M] (p : Nat.Primes)
    (hMF : M ≤ F) (hFT : F ≤ T)
    (hf : ∃ r : ℕ, relativeFinrank hMF = p.val ^ r)
    (ht : ∃ r : ℕ, relativeFinrank hFT = p.val ^ r) :
    ∃ r : ℕ, relativeFinrank (hMF.trans hFT) = p.val ^ r := by
  obtain ⟨r,hr⟩ := hf
  obtain ⟨s,hs⟩ := ht
  exact ⟨r+s,by rw [relative_mul hMF hFT, hr, hs, pow_add]⟩

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
variable {A ι : Type*} [CommGroup A] (χ : GQ →* A) (z : ι → Cycle E p) [Fintype ι]

/-- Any further field of p-power degree above the recording field has
the same subfields of prime-to-p degree over the abelian base. -/
theorem recording_descent (hχ : IsLocallyConstant χ)
    (hFT : fieldOf E p χ z ≤ T) (ht : ∃ r : ℕ, relativeFinrank hFT = p.val ^ r)
    {L : IntermediateField ℚ QB} (hKL : cut χ ≤ L) (hLT : L ≤ T)
    (hd : ¬ p.val ∣ relativeFinrank hKL) :
    L ≤ cut (joint E p χ) := by
  let _ := (cut_galois χ hχ).1
  obtain ⟨_,_⟩ := cut_galois _ (joint_lc E p χ hχ)
  exact prime_to_p_subfield p (abelian_le_joint E p χ hχ) _ hKL hLT
    (power_trans p (joint_le E p χ z hχ) hFT (field_power E p χ z hχ) ht) hd

theorem recording_quadratic (hp : 3 ≤ p.val) (hχ : IsLocallyConstant χ)
    {L : IntermediateField ℚ QB} (hKL : cut χ ≤ L) (hLF : L ≤ fieldOf E p χ z)
    (hd : relativeFinrank hKL = 2) :
    L ≤ torsionField E p ⊔ cut χ := by
  let _ := (cut_galois χ hχ).1
  obtain ⟨_,_⟩ := cut_galois _ (joint_lc E p χ hχ)
  rw [← joint_field E p χ hχ]
  exact prime_to_p_subfield p (abelian_le_joint E p χ hχ) (joint_le E p χ z hχ) hKL hLF
    (field_power E p χ z hχ) (by rw [hd]; exact Nat.not_dvd_of_pos_of_lt (by decide) hp)

end Fields

section Exceptional

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)

/-- The list of possible subfields for all levels 1 through b is finite.
The auxiliary recording fields and the cocycles do not occur in this list. -/
theorem finite_candidates (b : ℕ) :
    (⋃ n ∈ Set.Iio b, Set.Iic (cut (joint E p (level p n)))).Finite := by
  apply (Set.finite_Iio b).biUnion
  intro n _
  obtain ⟨_,_⟩ := cut_galois _ (joint_lc E p _ (level_lc p n))
  exact finite_below _

/-- The exceptional-root hypothesis in Lemke Oliver–Smith, Theorem 6.7,
for all test fields at all levels in a *fixed finite range*. The only input
about the exceptional number assigned to a given pair of fields is that
it is strictly below one. The analytic Chebotarev assertion is external. -/
theorem exceptional_gap (hp : 3 ≤ p.val) (b : ℕ)
    (exc : ℕ → IntermediateField ℚ QB → Prop)
    (β : ℕ → IntermediateField ℚ QB → ℝ)
    (hβ : ∀ n L, exc n L → β n L < 1) :
    ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ n < b,
      ∀ (F : IntermediateField ℚ QB) (hF : cut (joint E p (level p n)) ≤ F),
      (∃ r : ℕ, relativeFinrank hF = p.val ^ r) →
      ∀ (L : IntermediateField ℚ QB) (hL : cut (level p n) ≤ L),
      L ≤ F → relativeFinrank hL = 2 → exc n L →
      1 / (40 * Real.sqrt (Real.log H)) ≤ 1 - β n L := by
  have gap : Tendsto (fun H : ℝ => 1 / (40 * Real.sqrt (Real.log H))) atTop (𝓝 0) :=
    ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 40)).const_div_atTop 1
  apply eventually_atTop.mp
  apply (eventually_all_finite (Set.finite_Iio b)).mpr
  intro n _
  obtain ⟨_,_⟩ := cut_galois _ (joint_lc E p _ (level_lc p n))
  let _ := (cut_galois _ (level_lc p n)).1
  have h : ∀ᶠ H : ℝ in atTop, ∀ L ∈ Set.Iic (cut (joint E p (level p n))),
      exc n L → 1 / (40 * Real.sqrt (Real.log H)) ≤ 1 - β n L := by
    apply (eventually_all_finite (finite_below _)).mpr
    intro L _
    by_cases he : exc n L
    · exact (gap.eventually_lt_const (sub_pos.mpr (hβ n L he))).mono (fun _ hv _ => hv.le)
    · exact Eventually.of_forall (fun _ hx => False.elim (he hx))
  filter_upwards [h] with H hH F hF hpow L hL hLF hquad he
  have hd : ¬ p.val ∣ relativeFinrank hL := by
    rw [hquad]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  exact hH L (prime_to_p_subfield p (abelian_le_joint E p _ (level_lc p n))
    hF hL hLF hpow hd) he

end Exceptional

end ECPoints.Curve.Record

#print axioms ECPoints.Curve.Record.relative_dvd
#print axioms ECPoints.Curve.Record.coprime_subfield
#print axioms ECPoints.Curve.Record.descend_hom
#print axioms ECPoints.Curve.Record.kernel_pgroup
#print axioms ECPoints.Curve.Record.quotient_descends
#print axioms ECPoints.Curve.Record.field_power
#print axioms ECPoints.Curve.Record.recording_descent
#print axioms ECPoints.Curve.Record.recording_quadratic
#print axioms ECPoints.Curve.Record.finite_candidates
#print axioms ECPoints.Curve.Record.exceptional_gap
