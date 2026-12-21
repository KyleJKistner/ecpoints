import Bridge.JointHaarReduction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Almost-sure nondegeneracy of skew-Hermitian Haar measure (`abelian.tex` #L654-L656)

Proves unconditionally (zero `sorry`, standard axioms only) that for every odd prime `p`,
every cyclotomic level `k`, every dimension `d`, and every translation-invariant Borel
probability measure `μ` on `SkewHerm p k d` (under `cycloTopology p k`):

1. `measure_det_eq_zero_eq_zero`: `μ {U : SkewHerm p k d | U.1.det = 0} = 0`.
   Proof: translate `Z = {det = 0}` by `T(n) = (n * (ζ - ζ⁻¹)) • I_d ∈ SkewHerm p k d` for
   `n = 0, ..., M - 1`. Since `p` is odd, `ζ - ζ⁻¹ ≠ 0`, and `CycloRing p k` is a characteristic
   zero integral domain, so `-n * (ζ - ζ⁻¹)` are distinct; at most `d` of them can be roots of
   the monic degree-`d` polynomial `U.charpoly`. Integrating the indicator overlap bound
   `∑_{n < M} 1_{Z_n} ≤ d` against the translation-invariant probability measure `μ` yields
   `M * μ Z ≤ d` for all `M : ℕ`, hence `μ Z = 0`.
2. `measure_exists_killedByPiPow_eq_one`:
   `μ {U : SkewHerm p k d | ∃ m : ℕ, KilledByPiPow p k m (skewCoker U)} = 1`.
   (Unconditionally discharges `hAS` in `Bridge.JointHaarReduction`!)
3. `tendsto_measure_not_killedByPiPow_zero`:
   `Tendsto (fun m => (μ {U | ¬ KilledByPiPow p k m (skewCoker U)}).toReal) atTop (𝓝 0)`.
   (Unconditionally discharges `hHaarTail` in `Bridge.JointHaarReduction`!)
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology MeasureTheory
open scoped Classical ENNReal
open ECPoints.Statement ECPoints.Coef

section SkewHermHaar

variable (p : Nat.Primes) (k d : ℕ)

/-- `CycloRing p k` has characteristic zero (via injectivity of `𝓞 K →+* CycloRing p k`). -/
lemma charZero_cycloRing : CharZero (CycloRing p k) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let K := CyclotomicField (p.val ^ (k + 1)) ℚ
  have : IsCyclotomicExtension {p.val ^ (k + 1)} ℚ K :=
    CyclotomicField.isCyclotomicExtension _ _
  have : Nontrivial (ring (p.val ^ (k + 1)) K) := (reduction p.val k K).domain_nontrivial
  have hinj : Function.Injective
      (algebraMap (NumberField.RingOfIntegers K) (ring (p.val ^ (k + 1)) K)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hchar : CharZero (NumberField.RingOfIntegers K) := inferInstance
  change CharZero (ring (p.val ^ (k + 1)) K)
  exact ⟨fun m n hmn => hchar.cast_injective (hinj (by simpa [map_natCast] using hmn))⟩

/-- For odd prime `p` (`3 ≤ p.val`), `β = ζ - ζ⁻¹` is nonzero, skew-Hermitian (`star β = -β`),
and divisible by `π = ζ - 1`. -/
lemma skewScalar_spec (hp : 3 ≤ p.val) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    let M := standard p.val k
    let β : CycloRing p k := M.C.u - star M.C.u
    β ≠ 0 ∧ star β = -β ∧ M.C.π ∣ β := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let M := standard p.val k
  let β : CycloRing p k := M.C.u - star M.C.u
  have hstar : star β = -β := by
    simp only [β, star_sub, star_star, neg_sub]
  have hdvd : M.C.π ∣ β := by
    have heq : β = (1 + star M.C.u) * M.C.π := by
      have hu : M.C.u * star M.C.u = 1 := M.C.unitary
      change M.C.u - star M.C.u = (1 + star M.C.u) * (M.C.u - 1)
      linear_combination -hu
    rw [heq]
    exact dvd_mul_left _ _
  have hne : β ≠ 0 := by
    intro h0
    have heq : M.C.u = star M.C.u := sub_eq_zero.mp h0
    have hsq : M.C.u ^ 2 = 1 := by
      calc M.C.u ^ 2 = M.C.u * M.C.u := sq M.C.u
        _ = M.C.u * star M.C.u := by rw [← heq]
        _ = 1 := M.C.unitary
    have hdvd2 : p.val ^ (k + 1) ∣ 2 := M.primitive.dvd_of_pow_eq_one 2 hsq
    have hle2 : p.val ^ (k + 1) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
    have hge3 : 3 ≤ p.val ^ (k + 1) :=
      hp.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p.val)
    omega
  exact ⟨hne, hstar, hdvd⟩

/-- The diagonal skew-Hermitian shift `T(n) = (n * (ζ - ζ⁻¹)) • I_d ∈ SkewHerm p k d`. -/
def skewShift (hp : 3 ≤ p.val) (n : ℕ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    SkewHerm p k d :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  let M := standard p.val k
  let β : CycloRing p k := M.C.u - star M.C.u
  ⟨((n : CycloRing p k) * β) • (1 : Matrix (Fin d) (Fin d) (CycloRing p k)), by
    obtain ⟨_, hstar, hdvd⟩ := skewScalar_spec p k hp
    constructor
    · intro i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
        exact dvd_mul_of_dvd_right hdvd _
      · simp only [Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
        exact dvd_zero _
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
        star_mul', star_natCast, smul_eq_mul]
      by_cases hij : j = i
      · subst hij
        simp only [Matrix.one_apply_eq, mul_one, star_one]
        have hsb : star β = -β := hstar
        rw [hsb]
        ring
      · have hji : i ≠ j := fun h => hij h.symm
        simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hji]⟩

/-- The `π`-adic topology `cycloTopology p k` makes `CycloRing p k` a topological ring with
`{0}` closed. -/
lemma cycloTopology_isTopologicalRing :
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    IsTopologicalRing (CycloRing p k) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  exact (Ideal.nonarchimedean
    (Ideal.span ({(standard p.val k).C.π} : Set (CycloRing p k)))).toIsTopologicalRing

lemma cycloTopology_isClosed_singleton_zero :
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    IsClosed ({0} : Set (CycloRing p k)) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let M := standard p.val k
  let I : Ideal (CycloRing p k) := Ideal.span ({M.C.π} : Set (CycloRing p k))
  have hAdic' : IsAdic I := rfl
  have hAdic := isAdic_iff.mp hAdic'
  have : IsTopologicalRing (CycloRing p k) := cycloTopology_isTopologicalRing p k
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx0 : x ≠ 0 := hx
  -- By separation of `π`, there exists `n` such that `¬ π^n ∣ x`.
  have hex : ∃ n : ℕ, ¬ M.C.π ^ n ∣ x := by
    by_contra hall
    push Not at hall
    apply hx0
    apply M.C.uniformizer.separated M.C.ρ ((M.C.kernel _).mpr (dvd_refl _))
    exact hall
  obtain ⟨n, hn⟩ := hex
  have h0_mem : ((I ^ n : Ideal (CycloRing p k)) : Set (CycloRing p k)) ∈ 𝓝 (0 : CycloRing p k) :=
    (hAdic.1 n).mem_nhds (I ^ n).zero_mem
  have hx_mem : (fun y => y - x) ⁻¹' ((I ^ n : Ideal (CycloRing p k)) : Set (CycloRing p k)) ∈ 𝓝 x := by
    have hcont : Continuous (fun y : CycloRing p k => y - x) := continuous_id.sub continuous_const
    exact hcont.continuousAt.preimage_mem_nhds (by simpa only [sub_self] using h0_mem)
  refine Filter.mem_of_superset hx_mem ?_
  intro y hy hy0
  have hneg : -x ∈ I ^ n := by
    have : y - x ∈ ((I ^ n : Ideal (CycloRing p k)) : Set (CycloRing p k)) := hy
    simpa [Set.mem_singleton_iff.mp hy0] using this
  have hxIn : x ∈ I ^ n := by simpa using (I ^ n).neg_mem hneg
  have hpow : I ^ n = Ideal.span ({M.C.π ^ n} : Set (CycloRing p k)) := by
    simp [I, Ideal.span_singleton_pow]
  rw [hpow, Ideal.mem_span_singleton] at hxIn
  exact hn hxIn

/-- The determinant locus `{U : SkewHerm p k d | U.1.det = 0}` is closed (hence Borel measurable). -/
lemma isClosed_det_eq_zero :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    IsClosed {U : SkewHerm p k d | U.1.det = 0} := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  have : IsTopologicalRing (CycloRing p k) := cycloTopology_isTopologicalRing p k
  have hcont_det : Continuous (fun A : Matrix (Fin d) (Fin d) (CycloRing p k) => A.det) := by
    have hdet_eq : (fun A : Matrix (Fin d) (Fin d) (CycloRing p k) => A.det) =
        fun A => ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i : Fin d, A (σ i) i :=
      funext Matrix.det_apply
    rw [hdet_eq]
    refine continuous_finsetSum _ fun σ _ => ?_
    refine Continuous.const_smul ?_ _
    refine continuous_finsetProd _ fun i _ => ?_
    exact (continuous_apply i).comp (continuous_apply (σ i))
  have hcont : Continuous (fun U : SkewHerm p k d => U.1.det) :=
    hcont_det.comp continuous_subtype_val
  exact (cycloTopology_isClosed_singleton_zero p k).preimage hcont

/-- If `U` and `V` agree modulo `π^(m + 1)` entrywise, then their cokernels have the same
`KilledByPiPow p k m` property (via Nakayama `killedByPiPow_iff_mod_succ`). -/
lemma killedByPiPow_skewCoker_iff_of_sub_dvd (m : ℕ)
    {U V : letI : Fact p.val.Prime := ⟨p.property⟩; SkewHerm p k d}
    (hdvd : letI : Fact p.val.Prime := ⟨p.property⟩
      ∀ i j, (standard p.val k).C.π ^ (m + 1) ∣ U.1 i j - V.1 i j) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    KilledByPiPow p k m (skewCoker U) ↔ KilledByPiPow p k m (skewCoker V) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let M := standard p.val k
  let π : CycloRing p k := M.C.π
  -- Express `KilledByPiPow p k m (modPiPow p k (m + 1) (skewCoker W))` directly on `Fin d → 𝒪`.
  have hchar : ∀ W : SkewHerm p k d,
      KilledByPiPow p k m (skewCoker W) ↔
        ∀ v : Fin d → CycloRing p k,
          π ^ m • v ∈ LinearMap.range W.1.mulVecLin ⊔
            (Ideal.span ({π ^ (m + 1)} : Set (CycloRing p k)) •
              (⊤ : Submodule (CycloRing p k) (Fin d → CycloRing p k))) := by
    intro W
    have hFG : Module.Finite (CycloRing p k) (skewCoker W) := inferInstance
    rw [killedByPiPow_iff_mod_succ p k (skewCoker W)]
    constructor
    · intro h v
      have h0 := h (Submodule.Quotient.mk (Submodule.Quotient.mk v : skewCoker W))
      change Submodule.Quotient.mk (π ^ m • (Submodule.Quotient.mk v : skewCoker W)) = 0 at h0
      rw [Submodule.Quotient.mk_eq_zero] at h0
      -- `π^m • [v] ∈ (π^(m+1)) • ⊤` inside `skewCoker W` means `π^m • [v] = π^(m+1) • [w]`.
      have hsmul :
          (Ideal.span ({π ^ (m + 1)} : Set (CycloRing p k)) •
            (⊤ : Submodule (CycloRing p k) (skewCoker W))) =
          LinearMap.range (π ^ (m + 1) • (LinearMap.id : skewCoker W →ₗ[CycloRing p k] skewCoker W)) := by
        ext x
        simp only [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
          Submodule.mem_top, true_and, LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply]
      simp only [piPow] at h0
      rw [hsmul, LinearMap.mem_range] at h0
      obtain ⟨q, hq⟩ := h0
      induction q using Submodule.Quotient.induction_on with
      | _ w =>
        have hdiff : Submodule.Quotient.mk (π ^ m • v - π ^ (m + 1) • w) = (0 : skewCoker W) := by
          change (Submodule.Quotient.mk (π ^ m • v) : skewCoker W) -
            Submodule.Quotient.mk (π ^ (m + 1) • w) = 0
          have hq' : (Submodule.Quotient.mk (π ^ (m + 1) • w) : skewCoker W) =
              Submodule.Quotient.mk (π ^ m • v) := hq
          rw [hq', sub_self]
        rw [Submodule.Quotient.mk_eq_zero] at hdiff
        have hdecomp : π ^ m • v = (π ^ m • v - π ^ (m + 1) • w) + π ^ (m + 1) • w := by abel
        rw [hdecomp]
        refine Submodule.add_mem_sup hdiff ?_
        exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
    · intro h q
      induction q using Submodule.Quotient.induction_on with
      | _ q' =>
        induction q' using Submodule.Quotient.induction_on with
        | _ v =>
          change Submodule.Quotient.mk (Submodule.Quotient.mk (π ^ m • v) : skewCoker W) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h v)
          rw [← hab]
          have hmk : (Submodule.Quotient.mk (a + b) : skewCoker W) =
              Submodule.Quotient.mk b := by
            change (Submodule.Quotient.mk a : skewCoker W) + Submodule.Quotient.mk b = _
            rw [(Submodule.Quotient.mk_eq_zero _).mpr ha, zero_add]
          rw [hmk]
          rw [Submodule.ideal_span_singleton_smul] at hb ⊢
          rcases hb with ⟨w, _, rfl⟩
          exact ⟨Submodule.Quotient.mk w, Submodule.mem_top, rfl⟩
  -- Now show the two `sup` submodules are equal because `U - V ≡ 0 (mod π^(m+1))`.
  have hsup_eq :
      LinearMap.range U.1.mulVecLin ⊔
        (Ideal.span ({π ^ (m + 1)} : Set (CycloRing p k)) •
          (⊤ : Submodule (CycloRing p k) (Fin d → CycloRing p k))) =
      LinearMap.range V.1.mulVecLin ⊔
        (Ideal.span ({π ^ (m + 1)} : Set (CycloRing p k)) •
          (⊤ : Submodule (CycloRing p k) (Fin d → CycloRing p k))) := by
    let J := Ideal.span ({π ^ (m + 1)} : Set (CycloRing p k)) •
      (⊤ : Submodule (CycloRing p k) (Fin d → CycloRing p k))
    have hdiff_mem : ∀ w : Fin d → CycloRing p k, U.1.mulVec w - V.1.mulVec w ∈ J := by
      intro w
      -- Write `U.1 i j - V.1 i j = π^(m+1) * Q i j`.
      choose Q hQ using hdvd
      let u : Fin d → CycloRing p k := fun i => ∑ j : Fin d, Q i j * w j
      have heq : U.1.mulVec w - V.1.mulVec w = π ^ (m + 1) • u := by
        ext i
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have := hQ i j
        linear_combination this * w j
      rw [heq]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      rintro _ ⟨w, rfl⟩
      have hdecomp : U.1.mulVecLin w = V.1.mulVecLin w + (U.1.mulVec w - V.1.mulVec w) := by
        ext i; simp
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨w, rfl⟩ (hdiff_mem w)
    · refine sup_le ?_ le_sup_right
      rintro _ ⟨w, rfl⟩
      have hdecomp : V.1.mulVecLin w = U.1.mulVecLin w + -(U.1.mulVec w - V.1.mulVec w) := by
        ext i; simp
      rw [hdecomp]
      exact Submodule.add_mem_sup ⟨w, rfl⟩ (J.neg_mem (hdiff_mem w))
  rw [hchar U, hchar V, hsup_eq]

/-- For every `m : ℕ`, the set `{U : SkewHerm p k d | ¬ KilledByPiPow p k m (skewCoker U)}` is
open (and hence Borel measurable) under `cycloTopology p k`. -/
lemma isOpen_not_killedByPiPow (m : ℕ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    IsOpen {U : SkewHerm p k d | ¬ KilledByPiPow p k m (skewCoker U)} := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let M := standard p.val k
  let I : Ideal (CycloRing p k) := Ideal.span ({M.C.π} : Set (CycloRing p k))
  have hAdic' : IsAdic I := rfl
  have hAdic := isAdic_iff.mp hAdic'
  have : IsTopologicalRing (CycloRing p k) := cycloTopology_isTopologicalRing p k
  rw [isOpen_iff_mem_nhds]
  intro U₀ hU₀
  have hball0 : ((I ^ (m + 1) : Ideal (CycloRing p k)) : Set (CycloRing p k)) ∈
      𝓝 (0 : CycloRing p k) :=
    (hAdic.1 (m + 1)).mem_nhds (I ^ (m + 1)).zero_mem
  have hcoord : ∀ p_idx : Fin d × Fin d,
      {U : SkewHerm p k d | U.1 p_idx.1 p_idx.2 - U₀.1 p_idx.1 p_idx.2 ∈
        ((I ^ (m + 1) : Ideal (CycloRing p k)) : Set (CycloRing p k))} ∈ 𝓝 U₀ := by
    intro ⟨i, j⟩
    have hcont : Continuous (fun U : SkewHerm p k d => U.1 i j - U₀.1 i j) :=
      Continuous.sub (f := fun U : SkewHerm p k d => U.1 i j) (g := fun _ => U₀.1 i j)
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
        continuous_const
    have hval : U₀.1 i j - U₀.1 i j = 0 := sub_self _
    exact hcont.continuousAt.preimage_mem_nhds (hval.symm ▸ hball0)
  have hall : (⋂ p_idx : Fin d × Fin d,
      {U : SkewHerm p k d | U.1 p_idx.1 p_idx.2 - U₀.1 p_idx.1 p_idx.2 ∈
        ((I ^ (m + 1) : Ideal (CycloRing p k)) : Set (CycloRing p k))}) ∈ 𝓝 U₀ :=
    Filter.iInter_mem.mpr hcoord
  refine Filter.mem_of_superset hall ?_
  intro U hU hkill
  apply hU₀
  have hdvd : ∀ i j, M.C.π ^ (m + 1) ∣ U.1 i j - U₀.1 i j := by
    intro i j
    have hmem : U.1 i j - U₀.1 i j ∈ I ^ (m + 1) := by
      have := Set.mem_iInter.mp hU (i, j)
      exact this
    have hpow : I ^ (m + 1) = Ideal.span ({M.C.π ^ (m + 1)} : Set (CycloRing p k)) := by
      simp [I, Ideal.span_singleton_pow]
    rw [hpow, Ideal.mem_span_singleton] at hmem
    exact hmem
  exact (killedByPiPow_skewCoker_iff_of_sub_dvd p k d m hdvd).mp hkill

/-- **Main Theorem 1 (`abelian.tex` #L654-L656):**
For every odd prime `p` (`3 ≤ p.val`), every cyclotomic level `k`, every dimension `d`,
and every translation-invariant Borel probability measure `μ` on `SkewHerm p k d`,
the degenerate locus `{U | U.1.det = 0}` has measure `0`. -/
theorem measure_det_eq_zero_eq_zero (hp : 3 ≤ p.val)
    (μ : @Measure (letI : Fact p.val.Prime := ⟨p.property⟩; SkewHerm p k d) (by
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      exact borel (SkewHerm p k d)))
    (hProb :
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      IsProbabilityMeasure μ)
    (hInv :
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      Measure.IsAddLeftInvariant μ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
    μ {U : SkewHerm p k d | U.1.det = 0} = 0 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  have : BorelSpace (SkewHerm p k d) := ⟨rfl⟩
  have : IsProbabilityMeasure μ := hProb
  have : Measure.IsAddLeftInvariant μ := hInv
  have : IsTopologicalRing (CycloRing p k) := cycloTopology_isTopologicalRing p k
  have : CharZero (CycloRing p k) := charZero_cycloRing p k
  let M := standard p.val k
  let β : CycloRing p k := M.C.u - star M.C.u
  obtain ⟨hβ_ne, _, _⟩ := skewScalar_spec p k hp
  let Z : Set (SkewHerm p k d) := {U | U.1.det = 0}
  have hZ_meas : MeasurableSet Z := (isClosed_det_eq_zero p k d).measurableSet
  -- Key finite-overlap bound: for every `N : ℕ`, `N * μ Z ≤ d`.
  have hbound : ∀ N : ℕ, (N : ℝ≥0∞) * μ Z ≤ (d : ℝ≥0∞) := by
    intro N
    let Zn : ℕ → Set (SkewHerm p k d) := fun n => (fun U => skewShift p k d hp n + U) ⁻¹' Z
    have hZn_meas : ∀ n : ℕ, MeasurableSet (Zn n) := by
      intro n
      have hcont : Continuous (fun U : SkewHerm p k d => skewShift p k d hp n + U) :=
        continuous_const.add continuous_id
      exact hZ_meas.preimage hcont.measurable
    have hZn_eq : ∀ n : ℕ, μ (Zn n) = μ Z := fun n =>
      MeasureTheory.measure_preimage_add μ (skewShift p k d hp n) Z
    -- Pointwise overlap: for every `U`, at most `d` values of `n < N` satisfy `U ∈ Zn n`.
    have hoverlap : ∀ U : SkewHerm p k d,
        (∑ n ∈ Finset.range N, (Zn n).indicator (1 : SkewHerm p k d → ℝ≥0∞) U) ≤ (d : ℝ≥0∞) := by
      intro U
      let good := (Finset.range N).filter (fun n => U ∈ Zn n)
      have hsum_eq :
          (∑ n ∈ Finset.range N, (Zn n).indicator (1 : SkewHerm p k d → ℝ≥0∞) U) =
            (good.card : ℝ≥0∞) := by
        have hrew : ∀ n ∈ Finset.range N,
            (Zn n).indicator (1 : SkewHerm p k d → ℝ≥0∞) U =
              if U ∈ Zn n then (1 : ℝ≥0∞) else 0 := fun n _ => by
          simp [Set.indicator]
        rw [Finset.sum_congr rfl hrew, Finset.sum_boole]
      rw [hsum_eq]
      have hcard_le : good.card ≤ d := by
        -- Inject `good` into `U.1.charpoly.roots` via `n ↦ -(n * β)`.
        let r : ℕ → CycloRing p k := fun n => -((n : CycloRing p k) * β)
        have hr_inj : Function.Injective r := by
          intro n₁ n₂ heq
          have h1 : (n₁ : CycloRing p k) * β = (n₂ : CycloRing p k) * β := neg_inj.mp heq
          exact Nat.cast_injective (mul_right_cancel₀ hβ_ne h1)
        have hr_root : ∀ n ∈ good, r n ∈ U.1.charpoly.roots := by
          intro n hn
          have hdet0 : (skewShift p k d hp n + U).1.det = 0 := (Finset.mem_filter.mp hn).2
          rw [Polynomial.mem_roots (U.1.charpoly_monic.ne_zero)]
          -- Evaluate `U.1.charpoly` at `r n = -(n * β)`: equals `(-1)^d * det(U + (n*β) I_d)`.
          have heval :
              U.1.charpoly.eval (r n) =
                ((-1 : CycloRing p k) ^ d) * (skewShift p k d hp n + U).1.det := by
            have hchar : U.1.charpoly.eval (r n) =
                ((Polynomial.evalRingHom (r n)).mapMatrix U.1.charmatrix).det := by
              rw [Matrix.charpoly, ← RingHom.map_det]
              rfl
            rw [hchar]
            have hmat :
                (Polynomial.evalRingHom (r n)).mapMatrix U.1.charmatrix =
                  -(skewShift p k d hp n + U).1 := by
              ext i j
              by_cases hij : i = j
              · subst hij
                simp [Matrix.charmatrix, Matrix.diagonal, skewShift, r, β, M,
                  sub_eq_add_neg, add_comm]
              · simp [Matrix.charmatrix, Matrix.diagonal, skewShift, hij,
                  Matrix.one_apply_ne hij]
            rw [hmat, Matrix.det_neg, Fintype.card_fin]
          change U.1.charpoly.eval (r n) = 0
          rw [heval, hdet0, mul_zero]
        have hsub : (good.image r).val ≤ U.1.charpoly.roots := by
          rw [Multiset.le_iff_subset (good.image r).nodup]
          intro x hx
          rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨n, hn, rfl⟩
          exact hr_root n hn
        calc
          good.card = (good.image r).card := (Finset.card_image_of_injective good hr_inj).symm
          _ ≤ U.1.charpoly.roots.card := Multiset.card_le_card hsub
          _ ≤ U.1.charpoly.natDegree := Polynomial.card_roots' U.1.charpoly
          _ = d := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      exact_mod_cast hcard_le
    -- Integrate both sides over `μ`.
    calc
      (N : ℝ≥0∞) * μ Z = ∑ _n ∈ Finset.range N, μ Z := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ n ∈ Finset.range N, μ (Zn n) := by
        refine Finset.sum_congr rfl fun n _ => (hZn_eq n).symm
      _ = ∑ n ∈ Finset.range N, ∫⁻ U, (Zn n).indicator (1 : SkewHerm p k d → ℝ≥0∞) U ∂μ := by
        refine Finset.sum_congr rfl fun n _ => (lintegral_indicator_one (hZn_meas n)).symm
      _ = ∫⁻ U, (∑ n ∈ Finset.range N, (Zn n).indicator (1 : SkewHerm p k d → ℝ≥0∞) U) ∂μ :=
        (lintegral_finsetSum (Finset.range N)
          (f := fun n U => (Zn n).indicator (1 : SkewHerm p k d → ℝ≥0∞) U)
          fun n _ => measurable_const.indicator (hZn_meas n)).symm
      _ ≤ ∫⁻ _U, (d : ℝ≥0∞) ∂μ := lintegral_mono hoverlap
      _ = (d : ℝ≥0∞) := by simp [measure_univ]
  -- Deduce `μ Z = 0` from `∀ N, N * μ Z ≤ d`.
  by_contra hne
  have hpos : 0 < (μ Z).toReal := ENNReal.toReal_pos hne (measure_ne_top μ Z)
  obtain ⟨N, hN⟩ := exists_nat_gt ((d : ℝ) / (μ Z).toReal)
  have hreal : (N : ℝ) * (μ Z).toReal ≤ (d : ℝ) := by
    have h1 := hbound N
    have hto := ENNReal.toReal_mono (ENNReal.natCast_ne_top d) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hto
    exact hto
  have hgt : (d : ℝ) < (N : ℝ) * (μ Z).toReal := (div_lt_iff₀ hpos).mp hN
  linarith

/-- **Main Theorem 2 (discharges `hAS` unconditionally):**
Almost every skew-Hermitian matrix `U ∈ SkewHerm p k d` has a `π`-power torsion cokernel. -/
theorem measure_exists_killedByPiPow_eq_one (hp : 3 ≤ p.val)
    (μ : @Measure (letI : Fact p.val.Prime := ⟨p.property⟩; SkewHerm p k d) (by
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      exact borel (SkewHerm p k d)))
    (hProb :
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      IsProbabilityMeasure μ)
    (hInv :
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      Measure.IsAddLeftInvariant μ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
    μ {U : SkewHerm p k d | ∃ m : ℕ, KilledByPiPow p k m (skewCoker U)} = 1 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  have : BorelSpace (SkewHerm p k d) := ⟨rfl⟩
  have : IsProbabilityMeasure μ := hProb
  have hZ0 := measure_det_eq_zero_eq_zero p k d hp μ hProb hInv
  have hsub : ({U : SkewHerm p k d | U.1.det = 0})ᶜ ⊆
      {U : SkewHerm p k d | ∃ m : ℕ, KilledByPiPow p k m (skewCoker U)} := fun U hU =>
    exists_killedByPiPow_skewCoker_of_det_ne_zero p k U hU
  have hcomp : μ ({U : SkewHerm p k d | U.1.det = 0})ᶜ = 1 := by
    rw [measure_compl (isClosed_det_eq_zero p k d).measurableSet (measure_ne_top μ _),
        measure_univ, hZ0, tsub_zero]
  apply le_antisymm
  · simpa [measure_univ] using measure_mono (μ := μ) (Set.subset_univ _)
  · exact hcomp ▸ measure_mono hsub

/-- **Main Theorem 3 (discharges `hHaarTail` unconditionally):**
For every odd prime `p`, every `k, d`, and every translation-invariant Borel probability
measure `μ` on `SkewHerm p k d`, the torsion-exponent tail vanishes:
`(μ {U | ¬ KilledByPiPow p k m (skewCoker U)}).toReal → 0` as `m → ∞`. -/
theorem tendsto_measure_not_killedByPiPow_zero (hp : 3 ≤ p.val)
    (μ : @Measure (letI : Fact p.val.Prime := ⟨p.property⟩; SkewHerm p k d) (by
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      exact borel (SkewHerm p k d)))
    (hProb :
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      IsProbabilityMeasure μ)
    (hInv :
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      Measure.IsAddLeftInvariant μ) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
    Tendsto
      (fun m : ℕ => (μ {U : SkewHerm p k d | ¬ KilledByPiPow p k m (skewCoker U)}).toReal)
      atTop (𝓝 0) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  have : BorelSpace (SkewHerm p k d) := ⟨rfl⟩
  have : IsProbabilityMeasure μ := hProb
  let A : ℕ → Set (SkewHerm p k d) := fun m => {U | ¬ KilledByPiPow p k m (skewCoker U)}
  have hmeas : ∀ m, NullMeasurableSet (A m) μ := fun m =>
    (isOpen_not_killedByPiPow p k d m).measurableSet.nullMeasurableSet
  have hanti : Antitone A := by
    intro m₁ m₂ hle U hnot hkill
    apply hnot
    intro x
    change piPow p k m₂ • x = 0
    have hpow : piPow p k m₂ = piPow p k (m₂ - m₁) * piPow p k m₁ := by
      simp only [piPow, ← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul, hkill x, smul_zero]
  have hfin : ∃ m, μ (A m) ≠ ⊤ := ⟨0, measure_ne_top μ _⟩
  have htend := MeasureTheory.tendsto_measure_iInter_atTop hmeas hanti hfin
  have hinter0 : μ (⋂ m : ℕ, A m) = 0 := by
    have hsub : (⋂ m : ℕ, A m) ⊆ {U : SkewHerm p k d | U.1.det = 0} := by
      intro U hU
      by_contra hdet
      obtain ⟨m, hm⟩ := exists_killedByPiPow_skewCoker_of_det_ne_zero p k U hdet
      exact Set.mem_iInter.mp hU m hm
    exact le_antisymm ((measure_mono hsub).trans (measure_det_eq_zero_eq_zero p k d hp μ hProb hInv).le)
      bot_le
  rw [hinter0] at htend
  have hcont : ContinuousAt ENNReal.toReal 0 := ENNReal.continuousAt_toReal ENNReal.zero_ne_top
  simpa only [Function.comp_def, ENNReal.toReal_zero] using hcont.tendsto.comp htend

end SkewHermHaar

end ECPoints.Conductor

#print axioms ECPoints.Conductor.charZero_cycloRing
#print axioms ECPoints.Conductor.skewScalar_spec
#print axioms ECPoints.Conductor.measure_det_eq_zero_eq_zero
#print axioms ECPoints.Conductor.measure_exists_killedByPiPow_eq_one
#print axioms ECPoints.Conductor.tendsto_measure_not_killedByPiPow_zero
