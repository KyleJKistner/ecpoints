import Bridge.Statement
import Bridge.ConductorSieve
import Bridge.Inertia
import Bridge.TorsionFields

/-!
# Bridging `Statement.MarkedSpace G X` to `ECPoints.Marked` and `ECPoints.Stability`

Connects the locked target types in `Bridge.Statement` directly to the marked-field
and sieve machinery in `Bridge.Inertia`, `Bridge.TorsionFields`, `Bridge.Stability`,
and `Bridge.ConductorSieve`:
- `galEquiv φ : Gal(fixedField φ / ℚ) ≃* G` with `Marked.quotient (galEquiv φ) = φ.1`.
- `positiveMarkedSpace_finite` & `markedSpace_finite`: `(MarkedSpace G X).Finite`
  for every `X : ℝ` (via finite cyclotomic subfields `ℚ(ζ_f)` for `1 ≤ f ≤ ⌊X⌋₊`).
- `uniformProb_eq_mass`: exact equality between `Statement.uniformProb` on
  `MarkedSpace G X` and `ECPoints.Frequency.mass`.
- `oldTorsion_tendsto_one_of_frequent`: proves torsion stability (`Displacement.Old`)
  with probability → 1 on `MarkedSpace G X` from `Marked.Frequent`.
- `stabilityEvent_of_top_rank_and_old`: reduces `Statement.StabilityEvent E p φ`
  (all four conditions across all intermediate fields `J`) to top-field rank equality
  and `Old`, assuming `SAV.Corollary1_10`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace ECPoints.Conductor

open Filter Topology SAV
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Marked ECPoints.Reduction ECPoints.Frequency
open ECPoints.Curve ECPoints.Stability
open scoped Classical

section MarkedBridge

variable {G : Type} [CommGroup G] [Fintype G]

lemma fixingSubgroup_fixedField_eq_ker (φ : MarkedExt G) :
    (fixedField φ).fixingSubgroup = φ.1.ker := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have hopen : IsOpen (φ.1.ker : Set GQ) :=
    (isOpen_discrete ({1} : Set G)).preimage φ.2.1
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨φ.1.ker, φ.1.ker.isClosed_of_isOpen hopen⟩

lemma isGalois_fixedField (φ : MarkedExt G) : IsGalois ℚ (fixedField φ) := by
  have hnorm : (fixedField φ).fixingSubgroup.Normal := by
    rw [fixingSubgroup_fixedField_eq_ker]
    infer_instance
  exact (InfiniteGalois.normal_iff_isGalois (fixedField φ)).mp hnorm

attribute [local instance] isGalois_fixedField

lemma restrictNormalHom_surjective_qb (K : IntermediateField ℚ QB) [Normal ℚ K] :
    Function.Surjective (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := QB) K) := by
  intro τ
  refine ⟨τ.liftNormal QB, ?_⟩
  ext x
  exact (AlgEquiv.restrictNormal_commutes (τ.liftNormal QB) K x).trans
    (AlgEquiv.liftNormal_commutes τ QB x)

/-- Canonical isomorphism `Gal(F_φ / ℚ) ≃* G` induced by the marking `φ : GQ ↠ G`. -/
def galEquiv (φ : MarkedExt G) : Gal(fixedField φ / ℚ) ≃* G :=
  let r : GQ →* Gal(fixedField φ / ℚ) := AlgEquiv.restrictNormalHom (fixedField φ)
  have hr_surj : Function.Surjective r := restrictNormalHom_surjective_qb (fixedField φ)
  have hr_ker : r.ker = φ.1.ker := by
    rw [IntermediateField.restrictNormalHom_ker, fixingSubgroup_fixedField_eq_ker]
  (QuotientGroup.quotientKerEquivOfSurjective r hr_surj).symm.trans <|
    (QuotientGroup.quotientMulEquivOfEq hr_ker).trans <|
      QuotientGroup.quotientKerEquivOfSurjective φ.1 φ.2.2

theorem marked_quotient_eq (φ : MarkedExt G) :
    Marked.quotient (galEquiv φ) = φ.1 := by
  ext g
  let r : GQ →* Gal(fixedField φ / ℚ) := AlgEquiv.restrictNormalHom (fixedField φ)
  have hr_surj : Function.Surjective r := restrictNormalHom_surjective_qb (fixedField φ)
  have hq : (QuotientGroup.quotientKerEquivOfSurjective r hr_surj).symm (r g) =
      QuotientGroup.mk g :=
    (QuotientGroup.quotientKerEquivOfSurjective r hr_surj).symm_apply_apply (QuotientGroup.mk g)
  change galEquiv φ (r g) = φ.1 g
  unfold galEquiv
  simp only [MulEquiv.trans_apply]
  rw [hq]
  rfl

theorem marked_inertiaImage_eq (φ : MarkedExt G) (q : Nat.Primes) :
    Marked.inertiaImage (galEquiv φ) q = (inertia q).map (φ.1.comp (loc q)) := by
  simp [Marked.inertiaImage, marked_quotient_eq]

theorem exponent_fixedField (φ : MarkedExt G) :
    Exponent (fixedField φ) (Nat.card G) := by
  intro g
  apply (galEquiv φ).injective
  rw [map_pow, map_one]
  exact pow_card_eq_one'

/-! ## 2. Finiteness of `MarkedSpace G X` -/

lemma finiteDimensional_adjoin_finset (s : Finset QB) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set QB)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, IntermediateField.adjoin_empty]
    exact Module.Finite.equiv (IntermediateField.botEquiv (F := ℚ) (E := QB)).symm.toLinearEquiv
  | @insert a s _ ih =>
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set QB)) := ih
    let L := IntermediateField.adjoin ℚ (s : Set QB)
    let M : IntermediateField L QB := IntermediateField.adjoin L {a}
    have hM : FiniteDimensional L M :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
    have hM_Q : FiniteDimensional ℚ M := Module.Finite.trans L M
    have heq : IntermediateField.adjoin ℚ ((insert a s : Finset QB) : Set QB) =
        M.restrictScalars ℚ := by
      rw [Finset.coe_insert, Set.insert_eq, Set.union_comm, ← IntermediateField.adjoin_adjoin_left]
    rw [heq]
    exact hM_Q

lemma finiteDimensional_cyclotomicSubfield (f : ℕ) (hf : 0 < f) :
    FiniteDimensional ℚ (cyclotomicSubfield f) := by
  unfold cyclotomicSubfield
  have hfin : {ζ : QB | ζ ^ f = 1}.Finite := by
    have hne : (Polynomial.X ^ f - Polynomial.C 1 : Polynomial QB) ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
      omega
    exact (Polynomial.finite_setOfPred_isRoot hne).subset fun ζ hζ => by
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      exact sub_eq_zero.mpr hζ
  rw [← hfin.coe_toFinset]
  exact finiteDimensional_adjoin_finset hfin.toFinset

lemma isGalois_cyclotomicSubfield (f : ℕ) : IsGalois ℚ (cyclotomicSubfield f) := by
  have hnorm : (cyclotomicSubfield f).fixingSubgroup.Normal := by
    constructor
    intro h hh g
    rw [IntermediateField.mem_fixingSubgroup_iff] at hh ⊢
    intro x hx
    have hle : cyclotomicSubfield f ≤
        (cyclotomicSubfield f).comap (g⁻¹ : GQ).toAlgHom := by
      rw [cyclotomicSubfield, IntermediateField.adjoin_le_iff]
      intro ζ hζ
      show g⁻¹ ζ ∈ cyclotomicSubfield f
      exact IntermediateField.subset_adjoin ℚ _ (by
        change (g⁻¹ ζ) ^ f = 1
        rw [← map_pow, hζ, map_one])
    change g (h (g⁻¹ x)) = x
    rw [hh (g⁻¹ x) (hle hx)]
    change (g * g⁻¹) x = x
    rw [mul_inv_cancel]
    rfl
  exact (InfiniteGalois.normal_iff_isGalois (cyclotomicSubfield f)).mp hnorm

/-- Every marked `G`-extension `φ` with `fixedField φ ≤ cyclotomicSubfield f` factors uniquely
through `Gal(ℚ(ζ_f)/ℚ)`, so the fiber over each `f > 0` is finite. -/
lemma finite_markedExt_le_cyclotomic (f : ℕ) (hf : 0 < f) :
    {φ : MarkedExt G | fixedField φ ≤ cyclotomicSubfield f}.Finite := by
  let K := cyclotomicSubfield f
  have : FiniteDimensional ℚ K := finiteDimensional_cyclotomicSubfield f hf
  have : IsGalois ℚ K := isGalois_cyclotomicSubfield f
  have : Finite Gal(K / ℚ) := inferInstance
  let r : GQ →* Gal(K / ℚ) := AlgEquiv.restrictNormalHom K
  have hr_surj : Function.Surjective r := restrictNormalHom_surjective_qb K
  let toHom : {φ : MarkedExt G | fixedField φ ≤ K} → (Gal(K / ℚ) →* G) := fun φ =>
    (QuotientGroup.lift r.ker φ.1.1 (fun g hg => by
      have hsub : K.fixingSubgroup ≤ (fixedField φ.1).fixingSubgroup :=
        IntermediateField.fixingSubgroup_antitone φ.2
      rw [fixingSubgroup_fixedField_eq_ker] at hsub
      rw [IntermediateField.restrictNormalHom_ker] at hg
      exact hsub hg)).comp
      (QuotientGroup.quotientKerEquivOfSurjective r hr_surj).symm.toMonoidHom
  have htoHom_inj : Function.Injective toHom := by
    intro φ₁ φ₂ heq
    apply Subtype.ext
    apply Subtype.ext
    ext g
    have hq : (QuotientGroup.quotientKerEquivOfSurjective r hr_surj).symm (r g) =
        QuotientGroup.mk g :=
      (QuotientGroup.quotientKerEquivOfSurjective r hr_surj).symm_apply_apply (QuotientGroup.mk g)
    have h1 := congrArg (fun ψ : Gal(K / ℚ) →* G => ψ (r g)) heq
    dsimp only [toHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h1
    rw [hq] at h1
    exact h1
  have : Finite (Gal(K / ℚ) →* G) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact Set.finite_coe_iff.mp (Finite.of_injective toHom htoHom_inj)

/-- Marked `G`-extensions of positive conductor `≤ X`. -/
def PositiveMarkedSpace (G : Type) [CommGroup G] [Fintype G] (X : ℝ) : Set (MarkedExt G) :=
  {φ | 0 < kwConductor (fixedField φ) ∧ (kwConductor (fixedField φ) : ℝ) ≤ X}

theorem positiveMarkedSpace_finite (X : ℝ) :
    (PositiveMarkedSpace G X).Finite := by
  have hsub : PositiveMarkedSpace G X ⊆
      ⋃ f ∈ (Finset.Icc 1 ⌊X⌋₊ : Set ℕ), {φ : MarkedExt G | fixedField φ ≤ cyclotomicSubfield f} := by
    intro φ ⟨hpos, hle⟩
    have hne : ({f : ℕ | 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : kwConductor (fixedField φ) = 0 := by simp [kwConductor, hempty]
      omega
    have hmem := Nat.sInf_mem hne
    refine Set.mem_biUnion ?_ hmem.2
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos, Nat.le_floor hle⟩)
  refine Set.Finite.subset ?_ hsub
  exact (Finset.Icc 1 ⌊X⌋₊).finite_toSet.biUnion fun f hf =>
    finite_markedExt_le_cyclotomic f (Finset.mem_Icc.mp hf).1

/-- Under Kronecker–Weber (`∀ φ : MarkedExt G, ∃ f > 0, fixedField φ ≤ ℚ(ζ_f)`),
`MarkedSpace G X = PositiveMarkedSpace G X`, hence `MarkedSpace G X` is finite. -/
theorem markedSpace_eq_positive
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (X : ℝ) :
    MarkedSpace G X = PositiveMarkedSpace G X := by
  ext φ
  exact ⟨fun h => ⟨(Nat.sInf_mem (hKW φ)).1, h⟩, fun h => h.2⟩

theorem markedSpace_finite
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (X : ℝ) :
    (MarkedSpace G X).Finite := by
  rw [markedSpace_eq_positive hKW X]
  exact positiveMarkedSpace_finite X

/-! ## 3. Exact equality between `Statement.uniformProb` and `Frequency.mass` -/

theorem uniformProb_eq_mass {α : Type*} {S : Set α} (hS : S.Finite) (P : α → Prop) :
    uniformProb S P =
      Frequency.mass hS.toFinset (fun _ => (1 : ℝ) / (hS.toFinset.card : ℝ)) P := by
  unfold uniformProb Frequency.mass
  have hcardS : Nat.card S = hS.toFinset.card := by
    let : Fintype S := hS.fintype
    rw [Nat.card_eq_fintype_card, Set.Finite.card_toFinset]
  have hcardP : Nat.card {x : S | P x.1} = (hS.toFinset.filter P).card := by
    let : Fintype S := hS.fintype
    have hsubFin : ({x : S | P x.1} : Set S).Finite := Set.toFinite _
    let : Fintype {x : S | P x.1} := hsubFin.fintype
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_of_bijective (f := fun x : {x : S | P x.1} =>
      (⟨x.1.1, Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr x.1.2, x.2⟩⟩ :
        {a // a ∈ hS.toFinset.filter P})) ?_
    refine ⟨?_, ?_⟩
    · intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : {a // a ∈ hS.toFinset.filter P} → α) h))
    · intro y
      have hy := Finset.mem_filter.mp y.2
      exact ⟨⟨⟨y.1, hS.mem_toFinset.mp hy.1⟩, hy.2⟩, rfl⟩
  rw [hcardS, hcardP]
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  ring

/-! ## 4. Torsion stability with probability → 1 on `MarkedSpace G X` -/

lemma finiteDimensional_pointField {E : WeierstrassCurve ℚ} (P : Reduction.geometric E) :
    FiniteDimensional ℚ (Reduction.field P) := by
  unfold Reduction.field
  have hcoe : ({P.x, P.y} : Set QB) = (({P.x, P.y} : Finset QB) : Set QB) := by simp
  rw [hcoe]
  exact finiteDimensional_adjoin_finset {P.x, P.y}

/-- If the uniform sample on `MarkedSpace G X` satisfies `Marked.Frequent` for a generating
set `X_gen` of `G`, then torsion stability `Old (rational E (fixedField φ))` holds with
probability tending to `1` as `X → ∞`. -/
theorem oldTorsion_tendsto_one_of_frequent
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hNE : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty)
    (X_gen : Finset G) (hX : Subgroup.closure (X_gen : Set G) = ⊤)
    (hFreq :
      let W : ℝ → Finset (MarkedExt G) := fun X => (markedSpace_finite hKW X).toFinset
      let w : ℝ → MarkedExt G → ℝ := fun X _ => (1 : ℝ) / (W X).card
      Frequent (fixedField (G := G)) (galEquiv (G := G)) X_gen atTop W w) :
    Tendsto (fun X : ℝ =>
      uniformProb (MarkedSpace G X) (fun φ => Displacement.Old (Reduction.rational E (fixedField φ))))
      atTop (nhds 1) := by
  let W : ℝ → Finset (MarkedExt G) := fun X => (markedSpace_finite hKW X).toFinset
  let w : ℝ → MarkedExt G → ℝ := fun X _ => (1 : ℝ) / (W X).card
  have hw : ∀ X φ, φ ∈ W X → 0 ≤ w X φ := fun X _ _ => by dsimp [w]; positivity
  have hTfin : (exceptional E (Nat.card G)).Finite :=
    exceptional_finite E (Nat.card G) (Nat.card_pos (α := G))
  have hcomp : Tendsto (fun X =>
      Frequency.mass (W X) (w X) (fun φ => ¬ Displacement.Old (Reduction.rational E (fixedField φ))))
      atTop (nhds 0) := by
    have htr := Frequency.transfer
      (fun φ : MarkedExt G => ¬ Displacement.Old (Reduction.rational E (fixedField φ)))
      (fun _ => False)
      (fun B φ => B ≤ fixedField φ)
      atTop W w hw hTfin.toFinset (fun _ h => h.elim)
      (fun φ havoid hnot => hnot ((old_iff_avoids E (Nat.card G) (fixedField φ)
        (exponent_fixedField φ)).mpr
        (fun B hB => havoid B (hTfin.mem_toFinset.mpr hB))))
      (fun B hB => by
        have hBmem : B ∈ exceptional E (Nat.card G) := hTfin.mem_toFinset.mp hB
        obtain ⟨P, ⟨_, hne⟩, rfl⟩ := hBmem
        have : FiniteDimensional ℚ (Reduction.field P) := finiteDimensional_pointField P
        exact Marked.sparse (fixedField (G := G)) (galEquiv (G := G)) X_gen hX atTop W w
          hw hFreq (Reduction.field P) hne)
    have hz : ∀ X, Frequency.mass (W X) (w X) (fun _ => False) = 0 := fun X => by
      simp [Frequency.mass]
    simpa only [hz, sub_zero] using htr
  have h1 : Tendsto (fun X =>
      1 - Frequency.mass (W X) (w X)
        (fun φ => ¬ Displacement.Old (Reduction.rational E (fixedField φ))))
      atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hcomp
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hNE] with X hXne
  rw [uniformProb_eq_mass (markedSpace_finite hKW X)]
  have hcard_pos : (0 : ℝ) < (W X).card := by
    obtain ⟨φ, hφ⟩ := hXne
    have : 0 < (W X).card := Finset.card_pos.mpr ⟨φ, (markedSpace_finite hKW X).mem_toFinset.mpr hφ⟩
    exact_mod_cast this
  have hsum_one : ∑ φ ∈ W X, w X φ = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
  have hpart :
      Frequency.mass (W X) (w X) (fun φ => Displacement.Old (Reduction.rational E (fixedField φ))) +
      Frequency.mass (W X) (w X) (fun φ => ¬ Displacement.Old (Reduction.rational E (fixedField φ))) =
      1 := by
    unfold Frequency.mass
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun φ _ => ?_).trans hsum_one
    dsimp only
    by_cases h : Displacement.Old (Reduction.rational E (fixedField φ)) <;> simp [h]
  linarith

/-! ## 5. Pointwise reduction of `Statement.StabilityEvent` -/

/-- Under `SAV.Corollary1_10` and irreducibility of `E[p]`, `Statement.StabilityEvent E p φ`
(simultaneous point, rank, `p^∞`-Selmer corank, and `Sha[p^∞]`-finiteness stability across
all intermediate fields `J = F_φ^H`) follows from top-field rank stability + `Old`. -/
theorem stabilityEvent_of_top_rank_and_old
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (hi : (residual E p).IsIrreducible) (hGp : IsPGroup p.val G)
    (hCor10 : SAV.Corollary1_10) (φ : MarkedExt G)
    (hrank : Module.rank ℤ ((variety E).Point (fixedField φ)) =
      Module.rank ℤ ((variety E).Point ℚ))
    (hold : Displacement.Old (Stability.up (variety E) ℚ (fixedField φ))) :
    StabilityEvent E p φ := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let F := fixedField φ
  have hMW_F : Module.Finite ℤ ((variety E).Point F) := (hCor10 ℚ (variety E) F p.val).1
  have hfinrank : Module.finrank ℤ ((variety E).Point ℚ) =
      Module.finrank ℤ ((variety E).Point F) := by
    unfold Module.finrank
    rw [hrank]
  have hG_gal : IsPGroup p.val Gal(F / ℚ) :=
    hGp.of_injective (galEquiv φ).toMonoidHom (galEquiv φ).injective
  have htop_onto : Function.Surjective (Stability.up (variety E) ℚ F) :=
    (Stability.p_group_iff (variety E) ℚ F hG_gal (no_p_torsion E p hi)).mpr ⟨hfinrank, hold⟩
  intro H
  let J := intermediateField φ H
  have hle : J ≤ F := IntermediateField.fixedField_antitone (fun g hg => by
    show φ.1 g ∈ H
    rw [MonoidHom.mem_ker.mp hg]
    exact H.one_mem)
  let J_in_F : IntermediateField ℚ F :=
    { carrier := {x : F | x.1 ∈ J}
      mul_mem' := fun ha hb => J.mul_mem ha hb
      one_mem' := J.one_mem
      add_mem' := fun ha hb => J.add_mem ha hb
      zero_mem' := J.zero_mem
      algebraMap_mem' := fun r => J.algebraMap_mem r
      inv_mem' := fun {_} ha => J.inv_mem ha }
  let eJ : J ≃ₐ[ℚ] J_in_F :=
    { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hJ_in_F_onto : Function.Surjective (Stability.up (variety E) ℚ J_in_F) :=
    Stability.intermediate (variety E) ℚ F htop_onto J_in_F
  have hJ_onto : Function.Surjective (Stability.up (variety E) ℚ J) := by
    intro y
    obtain ⟨x, hx⟩ := hJ_in_F_onto ((variety E).map eJ.toAlgHom y)
    refine ⟨x, (variety E).map_injective eJ.toAlgHom ?_⟩
    have hcomp : eJ.toAlgHom.comp (IsScalarTower.toAlgHom ℚ ℚ J) =
        IsScalarTower.toAlgHom ℚ ℚ J_in_F := AlgHom.ext fun r => by simp [eJ]
    exact ((variety E).map_comp eJ.toAlgHom _ x).symm.trans (by rw [hcomp]; exact hx)
  let ePts : (variety E).Point ℚ ≃+ (variety E).Point J :=
    AddEquiv.ofBijective (Stability.up (variety E) ℚ J)
      ⟨(variety E).map_injective _, hJ_onto⟩
  have hJ_rank : Module.rank ℤ ((variety E).Point J) = Module.rank ℤ ((variety E).Point ℚ) :=
    ePts.toIntLinearEquiv.rank_eq.symm
  obtain ⟨_, _, ⟨κQ, hκQ, _⟩, ⟨ρQ, hρQ, _⟩, hQ⟩ := hCor10 ℚ (variety E) ℚ p.val
  obtain ⟨_, _, ⟨κJ, hκJ, _⟩, ⟨ρJ, hρJ, _⟩, hJ⟩ := hCor10 ℚ (variety E) J p.val
  have hJ_corank :
      SAV.Selmer.corank p.val ((variety E).SelInf J p.val) =
      SAV.Selmer.corank p.val ((variety E).SelInf ℚ p.val) := by
    rw [(hJ κJ ρJ hκJ hρJ).2.2.2.1, (hQ κQ ρQ hκQ hρQ).2.2.2.1, hJ_rank]
  refine ⟨hJ_onto, hJ_rank, hJ_corank, ?_⟩
  intro _ _ _ κJ' hκJ'
  exact (hJ κJ' ρJ hκJ' hρJ).2.2.1

end MarkedBridge

end ECPoints.Conductor

#print axioms ECPoints.Conductor.galEquiv
#print axioms ECPoints.Conductor.marked_quotient_eq
#print axioms ECPoints.Conductor.positiveMarkedSpace_finite
#print axioms ECPoints.Conductor.markedSpace_finite
#print axioms ECPoints.Conductor.uniformProb_eq_mass
#print axioms ECPoints.Conductor.oldTorsion_tendsto_one_of_frequent
#print axioms ECPoints.Conductor.stabilityEvent_of_top_rank_and_old
