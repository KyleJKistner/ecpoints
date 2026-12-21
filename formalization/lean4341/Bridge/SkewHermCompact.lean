import Bridge.SkewHermHaar
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Compactness of `CycloRing p k` and `SkewHerm p k d`, and canonical Haar probability measure

Proves unconditionally (zero `sorry`, standard axioms only):
1. `finite_quot_piPow`: for every `n : ℕ`, `CycloRing p k ⧸ Ideal.span {π ^ n}` is finite.
2. `compactSpace_cycloRing` & `t2Space_cycloRing`: under `cycloTopology p k`, `CycloRing p k`
   embeds as a closed subset of the compact Hausdorff product `∀ n, CycloRing p k ⧸ (π^n)`
   (using completeness `(standard p.val k).complete`), hence is a compact Hausdorff topological ring.
3. `continuous_star_cycloRing`: the involution `star` is continuous on `CycloRing p k`.
4. `isClosed_skewHerm`, `compactSpace_skewHerm`, `t2Space_skewHerm`:
   `SkewHerm p k d` is a closed additive subgroup of `Matrix (Fin d) (Fin d) (CycloRing p k)`,
   hence a compact Hausdorff topological additive group.
5. `skewHermHaar`: canonical Borel additive Haar probability measure on `SkewHerm p k d`
   (`IsProbabilityMeasure` and `Measure.IsAddLeftInvariant`), unconditionally providing the
   Haar witness needed by `Bridge.JointHaarReduction` and `Bridge.IrreducibleAssembly`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology MeasureTheory TopologicalSpace
open scoped Classical
open ECPoints.Statement ECPoints.Coef

section Compactness

variable (p : Nat.Primes) (k d : ℕ)

/-- Quotient ring `𝒪 / (π^n)` for `𝒪 = CycloRing p k`. -/
abbrev CycloQuot (n : ℕ) : Type :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  CycloRing p k ⧸ Ideal.span ({(standard p.val k).C.π ^ n} : Set (CycloRing p k))

/-- Every quotient `𝒪 / (π^n)` is finite (by induction on `n`, using `𝒪 / (π) ≃ ZMod p`). -/
theorem finite_cycloQuot (n : ℕ) : Finite (CycloQuot p k n) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let M := standard p.val k
  let π : CycloRing p k := M.C.π
  induction n with
  | zero =>
    have htop : Ideal.span ({π ^ 0} : Set (CycloRing p k)) = ⊤ := by
      simp
    have hsub : Subsingleton (CycloQuot p k 0) := by
      constructor
      intro a b
      induction a using Submodule.Quotient.induction_on with
      | _ x =>
        induction b using Submodule.Quotient.induction_on with
        | _ y =>
          apply (Submodule.Quotient.eq _).mpr
          change x - y ∈ Ideal.span ({π ^ 0} : Set (CycloRing p k))
          rw [htop]
          trivial
    exact Finite.of_subsingleton
  | succ n ih =>
    -- Define the surjection `ZMod p × CycloQuot p k n → CycloQuot p k (n + 1)` via
    -- `(c, [x]) ↦ [x + π^n * lift(c)]`, showing `CycloQuot p k (n + 1)` is finite.
    let liftZ : ZMod p.val → CycloRing p k := Function.surjInv M.C.surj
    have hliftZ : ∀ c : ZMod p.val, M.C.ρ (liftZ c) = c := Function.surjInv_eq M.C.surj
    let liftQ : CycloQuot p k n → CycloRing p k :=
      Function.surjInv (Ideal.Quotient.mk_surjective (I := Ideal.span ({π ^ n} : Set (CycloRing p k))))
    have hliftQ : ∀ q : CycloQuot p k n, Ideal.Quotient.mk _ (liftQ q) = q :=
      Function.surjInv_eq (Ideal.Quotient.mk_surjective (I := Ideal.span ({π ^ n} : Set (CycloRing p k))))
    let f : ZMod p.val × CycloQuot p k n → CycloQuot p k (n + 1) :=
      fun z => Ideal.Quotient.mk _ (liftQ z.2 + π ^ n * liftZ z.1)
    have hf_surj : Function.Surjective f := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      let q : CycloQuot p k n := Ideal.Quotient.mk _ x
      have hdiff_mem : x - liftQ q ∈ Ideal.span ({π ^ n} : Set (CycloRing p k)) := by
        rw [← Ideal.Quotient.eq, hliftQ q]
      rw [Ideal.mem_span_singleton] at hdiff_mem
      obtain ⟨t, ht⟩ := hdiff_mem
      let c : ZMod p.val := M.C.ρ t
      have ht_sub : M.C.ρ (t - liftZ c) = 0 := by
        rw [map_sub, hliftZ c, sub_self]
      have hpi_dvd : π ∣ t - liftZ c := (M.C.kernel (t - liftZ c)).mp ht_sub
      obtain ⟨w, hw⟩ := hpi_dvd
      refine ⟨(c, q), ?_⟩
      dsimp only [f]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      refine ⟨-w, ?_⟩
      calc
        liftQ q + π ^ n * liftZ c - x
            = -(x - liftQ q - π ^ n * liftZ c) := by ring
        _ = -(π ^ n * (t - liftZ c)) := by rw [ht]; ring
        _ = -(π ^ n * (π * w)) := by rw [hw]
        _ = π ^ (n + 1) * (-w) := by ring
    have : Finite (ZMod p.val) := inferInstance
    have : Finite (ZMod p.val × CycloQuot p k n) := inferInstance
    exact Finite.of_surjective f hf_surj

/-- The canonical projection `CycloRing p k → ∀ n, CycloQuot p k n`. -/
private def cycloProj (x : CycloRing p k) (n : ℕ) : CycloQuot p k n :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Ideal.Quotient.mk _ x

/-- Transition map `CycloQuot p k (n + 1) → CycloQuot p k n`. -/
private def cycloStep (n : ℕ) : CycloQuot p k (n + 1) →+* CycloQuot p k n :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  Ideal.Quotient.factor (by
    rw [Ideal.span_singleton_le_span_singleton]
    exact pow_dvd_pow _ (Nat.le_succ n))

/-- `CycloRing p k` is a compact Hausdorff topological ring under `cycloTopology p k`. -/
theorem compactSpace_and_t2Space_cycloRing :
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    CompactSpace (CycloRing p k) ∧ T2Space (CycloRing p k) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let M := standard p.val k
  let π : CycloRing p k := M.C.π
  let I : Ideal (CycloRing p k) := Ideal.span ({π} : Set (CycloRing p k))
  -- Give each finite quotient `CycloQuot p k n` the discrete topology.
  let : ∀ n : ℕ, TopologicalSpace (CycloQuot p k n) := fun _ => ⊥
  have : ∀ n : ℕ, DiscreteTopology (CycloQuot p k n) := fun _ => ⟨rfl⟩
  have : ∀ n : ℕ, Finite (CycloQuot p k n) := finite_cycloQuot p k
  have : ∀ n : ℕ, CompactSpace (CycloQuot p k n) := fun _ => inferInstance
  have : ∀ n : ℕ, T2Space (CycloQuot p k n) := fun _ => inferInstance
  let P := ∀ n : ℕ, CycloQuot p k n
  have : CompactSpace P := Pi.compactSpace
  have : T2Space P := Pi.t2Space
  -- Show `cycloProj p k` is injective.
  have hinj : Function.Injective (cycloProj p k) := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply M.C.uniformizer.separated M.C.ρ ((M.C.kernel _).mpr (dvd_refl _))
    intro n
    have hn : Ideal.Quotient.mk (Ideal.span ({π ^ n} : Set (CycloRing p k))) x =
        Ideal.Quotient.mk _ y := congrFun hxy n
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hn
    exact hn
  -- Show `cycloTopology p k` equals the induced topology from `cycloProj p k`.
  have hind : cycloTopology p k = TopologicalSpace.induced (cycloProj p k) inferInstance := by
    let τ₁ : TopologicalSpace (CycloRing p k) := cycloTopology p k
    let τ₂ : TopologicalSpace (CycloRing p k) :=
      TopologicalSpace.induced (cycloProj p k) inferInstance
    have hTR1 : @IsTopologicalRing (CycloRing p k) τ₁ _ := cycloTopology_isTopologicalRing p k
    have hTAG1 : @IsTopologicalAddGroup (CycloRing p k) τ₁ _ :=
      @IsTopologicalRing.isTopologicalAddGroup _ _ τ₁ hTR1
    -- `cycloProj p k` is an `AddMonoidHom`, so `τ₂` is also a topological add group!
    let projHom : CycloRing p k →+ P :=
      { toFun := cycloProj p k
        map_zero' := funext fun n => map_zero _
        map_add' := fun x y => funext fun n => map_add _ x y }
    have : ∀ n : ℕ, IsTopologicalAddGroup (CycloQuot p k n) := fun _ =>
      { continuous_add := continuous_of_discreteTopology
        continuous_neg := continuous_of_discreteTopology }
    have : IsTopologicalAddGroup P := Pi.isTopologicalAddGroup
    have hTAG2 : @IsTopologicalAddGroup (CycloRing p k) τ₂ _ :=
      isTopologicalAddGroup_induced projHom
    -- Compare neighborhoods of `0` in `τ₁` and `τ₂`.
    have hnhds : @nhds (CycloRing p k) τ₁ 0 = @nhds (CycloRing p k) τ₂ 0 := by
      apply Filter.ext
      intro s
      have h1 : s ∈ @nhds (CycloRing p k) τ₁ 0 ↔
          ∃ n : ℕ, ((I ^ n : Ideal (CycloRing p k)) : Set (CycloRing p k)) ⊆ s := by
        simpa using (I.hasBasis_nhds_zero_adic).mem_iff (t := s)
      have h2 : s ∈ @nhds (CycloRing p k) τ₂ 0 ↔
          ∃ n : ℕ, ((I ^ n : Ideal (CycloRing p k)) : Set (CycloRing p k)) ⊆ s := by
        rw [nhds_induced, Filter.mem_comap]
        constructor
        · rintro ⟨t, ht, hts⟩
          rw [nhds_pi, Filter.mem_pi'] at ht
          obtain ⟨F, u, hu, hFu⟩ := ht
          set N := F.sup id
          refine ⟨N, fun x hx => hts (hFu fun n hn => ?_)⟩
          have hnN : n ≤ N := Finset.le_sup (f := id) hn
          have hpow : I ^ N = Ideal.span ({π ^ N} : Set (CycloRing p k)) := by
            simp [I, Ideal.span_singleton_pow]
          have hxN : π ^ N ∣ x := by
            have : x ∈ I ^ N := hx
            rwa [hpow, Ideal.mem_span_singleton] at this
          have hxn : π ^ n ∣ x := (pow_dvd_pow π hnN).trans hxN
          have hq0 : cycloProj p k x n = 0 := by
            change Ideal.Quotient.mk _ x = 0
            rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
            exact hxn
          have h0u : (0 : CycloQuot p k n) ∈ u n := mem_of_mem_nhds (hu n)
          simpa [hq0] using h0u
        · rintro ⟨n, hns⟩
          let t : Set P := {f : P | f n = 0}
          have ht_open : IsOpen t :=
            (isOpen_discrete ({0} : Set (CycloQuot p k n))).preimage (continuous_apply n)
          have ht_nhds : t ∈ 𝓝 (cycloProj p k 0) :=
            ht_open.mem_nhds (by change Ideal.Quotient.mk _ 0 = 0; simp)
          refine ⟨t, ht_nhds, fun x hx => hns ?_⟩
          have hq0 : Ideal.Quotient.mk (Ideal.span ({π ^ n} : Set (CycloRing p k))) x = 0 := hx
          rw [Ideal.Quotient.eq_zero_iff_mem] at hq0
          have hpow : I ^ n = Ideal.span ({π ^ n} : Set (CycloRing p k)) := by
            simp [I, Ideal.span_singleton_pow]
          change x ∈ I ^ n
          rwa [hpow]
      exact h1.trans h2.symm
    exact @IsTopologicalAddGroup.ext _ _ τ₁ τ₂ hTAG1 hTAG2 hnhds
  -- Show `Set.range (cycloProj p k)` is closed in `P` (using `M.complete`).
  have hrange :
      Set.range (cycloProj p k) =
        ⋂ n : ℕ, {f : P | cycloStep p k n (f (n + 1)) = f n} := by
    ext f
    simp only [Set.mem_range, Set.mem_iInter]
    constructor
    · rintro ⟨x, rfl⟩ n
      rfl
    · intro hcomp
      let s : ℕ → CycloRing p k := fun n =>
        Function.surjInv
          (Ideal.Quotient.mk_surjective (I := Ideal.span ({π ^ n} : Set (CycloRing p k)))) (f n)
      have hs : ∀ n, Ideal.Quotient.mk (Ideal.span ({π ^ n} : Set (CycloRing p k))) (s n) = f n :=
        fun n => Function.surjInv_eq
          (Ideal.Quotient.mk_surjective (I := Ideal.span ({π ^ n} : Set (CycloRing p k)))) (f n)
      have hstep : ∀ n : ℕ, π ^ n ∣ s (n + 1) - s n := by
        intro n
        have h1 : cycloStep p k n (Ideal.Quotient.mk _ (s (n + 1))) =
            Ideal.Quotient.mk _ (s n) := by
          rw [hs (n + 1), hs n]
          exact hcomp n
        have h2 : Ideal.Quotient.mk (Ideal.span ({π ^ n} : Set (CycloRing p k))) (s (n + 1)) =
            Ideal.Quotient.mk _ (s n) := h1
        rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h2
        exact h2
      obtain ⟨y, hy⟩ := M.complete s hstep
      refine ⟨y, funext fun n => ?_⟩
      rw [← hs n]
      change Ideal.Quotient.mk (Ideal.span ({π ^ n} : Set (CycloRing p k))) y =
        Ideal.Quotient.mk _ (s n)
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact hy n
  have hclosed_range : IsClosed (Set.range (cycloProj p k)) := by
    rw [hrange]
    refine isClosed_iInter fun n => ?_
    exact isClosed_eq
      ((continuous_of_discreteTopology (f := (cycloStep p k n : CycloQuot p k (n + 1) → CycloQuot p k n))).comp
        (continuous_apply (n + 1)))
      (continuous_apply n)
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  have hisInd : Topology.IsInducing (cycloProj p k) := ⟨hind⟩
  have hisEmb : Topology.IsEmbedding (cycloProj p k) := ⟨hisInd, hinj⟩
  have hcomp_univ : IsCompact (Set.univ : Set (CycloRing p k)) := by
    rw [hisInd.isCompact_iff, Set.image_univ]
    exact hclosed_range.isCompact
  exact ⟨⟨hcomp_univ⟩, hisEmb.t2Space⟩

theorem compactSpace_cycloRing :
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    CompactSpace (CycloRing p k) :=
  (compactSpace_and_t2Space_cycloRing p k).1

theorem t2Space_cycloRing :
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    T2Space (CycloRing p k) :=
  (compactSpace_and_t2Space_cycloRing p k).2

/-- The involution `star` on `CycloRing p k` is continuous under `cycloTopology p k`. -/
theorem continuous_star_cycloRing :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    Continuous (star : CycloRing p k → CycloRing p k) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  have : IsTopologicalRing (CycloRing p k) := cycloTopology_isTopologicalRing p k
  let M := standard p.val k
  let π : CycloRing p k := M.C.π
  let I : Ideal (CycloRing p k) := Ideal.span ({π} : Set (CycloRing p k))
  have hstar_pi : π ∣ star π := by
    have heq : star π = -(star M.C.u) * π := by
      have hu : M.C.u * star M.C.u = 1 := M.C.unitary
      change star (M.C.u - 1) = -(star M.C.u) * (M.C.u - 1)
      rw [star_sub, star_one]
      linear_combination hu
    rw [heq]
    exact dvd_mul_left _ _
  let starHom : CycloRing p k →+ CycloRing p k :=
    { toFun := star
      map_zero' := star_zero _
      map_add' := star_add }
  refine continuous_of_continuousAt_zero starHom ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]
  intro s hs
  obtain ⟨n, -, hns⟩ := (I.hasBasis_nhds_zero_adic).mem_iff.mp hs
  have hpow : I ^ n = Ideal.span ({π ^ n} : Set (CycloRing p k)) := by
    simp [I, Ideal.span_singleton_pow]
  have hmem0 : ((I ^ n : Ideal (CycloRing p k)) : Set (CycloRing p k)) ∈ 𝓝 (0 : CycloRing p k) :=
    ((isAdic_iff.mp (rfl : IsAdic I)).1 n).mem_nhds (I ^ n).zero_mem
  refine Filter.mem_of_superset hmem0 fun x hx => hns ?_
  change star x ∈ I ^ n
  rw [SetLike.mem_coe, hpow, Ideal.mem_span_singleton] at hx
  rw [hpow, Ideal.mem_span_singleton]
  obtain ⟨y, hy⟩ := hx
  rw [hy, star_mul', star_pow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hstar_pi n) _

/-- `SkewHerm p k d` is a closed additive subgroup of `Matrix (Fin d) (Fin d) (CycloRing p k)`. -/
theorem isClosed_skewHerm :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    IsClosed (SkewHerm p k d : Set (Matrix (Fin d) (Fin d) (CycloRing p k))) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  have : IsTopologicalRing (CycloRing p k) := cycloTopology_isTopologicalRing p k
  have : T2Space (CycloRing p k) := t2Space_cycloRing p k
  let M := standard p.val k
  let I : Ideal (CycloRing p k) := Ideal.span ({M.C.π} : Set (CycloRing p k))
  -- `(I : Set 𝒪)` is an open additive subgroup of `𝒪`, hence closed!
  have hI_open : IsOpen (I : Set (CycloRing p k)) := by
    have h1 := (isAdic_iff.mp (rfl : IsAdic I)).1 1
    simpa only [pow_one] using h1
  have hI_closed : IsClosed (I : Set (CycloRing p k)) :=
    AddSubgroup.isClosed_of_isOpen I.toAddSubgroup hI_open
  have hset :
      (SkewHerm p k d : Set (Matrix (Fin d) (Fin d) (CycloRing p k))) =
        (⋂ (p_idx : Fin d × Fin d), {A | A p_idx.1 p_idx.2 ∈ (I : Set (CycloRing p k))}) ∩
        (⋂ (p_idx : Fin d × Fin d), {A | star (A p_idx.2 p_idx.1) = -A p_idx.1 p_idx.2}) := by
    ext A
    simp only [SetLike.mem_coe, SkewHerm, AddSubgroup.mem_mk,
      Set.mem_inter_iff, Set.mem_iInter, Prod.forall, I, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨hdvd, hct⟩
      refine ⟨hdvd, fun i j => ?_⟩
      have := congrFun (congrFun hct i) j
      simpa [Matrix.conjTranspose_apply] using this
    · rintro ⟨hdvd, hct⟩
      refine ⟨hdvd, ?_⟩
      ext i j
      simpa [Matrix.conjTranspose_apply] using hct i j
  rw [hset]
  refine IsClosed.inter (isClosed_iInter fun ⟨i, j⟩ => ?_) (isClosed_iInter fun ⟨i, j⟩ => ?_)
  · exact hI_closed.preimage ((continuous_apply j).comp (continuous_apply i))
  · exact isClosed_eq
      ((continuous_star_cycloRing p k).comp ((continuous_apply i).comp (continuous_apply j)))
      (continuous_neg.comp ((continuous_apply j).comp (continuous_apply i)))

/-- `SkewHerm p k d` is a compact Hausdorff topological additive group. -/
theorem compactSpace_skewHerm :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    CompactSpace (SkewHerm p k d) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  have : CompactSpace (CycloRing p k) := compactSpace_cycloRing p k
  have : CompactSpace (Matrix (Fin d) (Fin d) (CycloRing p k)) := Pi.compactSpace
  exact isCompact_iff_compactSpace.mp (isClosed_skewHerm p k d).isCompact

theorem t2Space_skewHerm :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    T2Space (SkewHerm p k d) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  have : T2Space (CycloRing p k) := t2Space_cycloRing p k
  exact inferInstance

/-! ## Canonical additive Haar probability measure on `SkewHerm p k d` -/

/-- The canonical additive Haar probability measure on the compact Hausdorff topological
additive group `SkewHerm p k d`. -/
def skewHermHaar :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
    Measure (SkewHerm p k d) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
  letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  letI : IsTopologicalRing (CycloRing p k) := cycloTopology_isTopologicalRing p k
  letI : CompactSpace (SkewHerm p k d) := compactSpace_skewHerm p k d
  letI : T2Space (SkewHerm p k d) := t2Space_skewHerm p k d
  letI : LocallyCompactSpace (SkewHerm p k d) := inferInstance
  letI : BorelSpace (SkewHerm p k d) := ⟨rfl⟩
  let K : PositiveCompacts (SkewHerm p k d) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  Measure.addHaarMeasure K

/-- `skewHermHaar p k d` is a left-translation-invariant Borel probability measure! -/
theorem skewHermHaar_spec :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
    IsProbabilityMeasure (skewHermHaar p k d) ∧
      Measure.IsAddLeftInvariant (skewHermHaar p k d) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  have : IsTopologicalRing (CycloRing p k) := cycloTopology_isTopologicalRing p k
  have : CompactSpace (SkewHerm p k d) := compactSpace_skewHerm p k d
  have : T2Space (SkewHerm p k d) := t2Space_skewHerm p k d
  have : LocallyCompactSpace (SkewHerm p k d) := inferInstance
  have : BorelSpace (SkewHerm p k d) := ⟨rfl⟩
  let K : PositiveCompacts (SkewHerm p k d) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have hprob : IsProbabilityMeasure (Measure.addHaarMeasure K) := by
    constructor
    exact Measure.addHaarMeasure_self (K₀ := K)
  have hinv : Measure.IsAddLeftInvariant (Measure.addHaarMeasure K) := inferInstance
  exact ⟨hprob, hinv⟩

end Compactness

end ECPoints.Conductor

#print axioms ECPoints.Conductor.finite_cycloQuot
#print axioms ECPoints.Conductor.compactSpace_cycloRing
#print axioms ECPoints.Conductor.t2Space_cycloRing
#print axioms ECPoints.Conductor.continuous_star_cycloRing
#print axioms ECPoints.Conductor.isClosed_skewHerm
#print axioms ECPoints.Conductor.compactSpace_skewHerm
#print axioms ECPoints.Conductor.skewHermHaar
#print axioms ECPoints.Conductor.skewHermHaar_spec
