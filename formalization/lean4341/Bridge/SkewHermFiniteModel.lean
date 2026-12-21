import Bridge.SkewHermCompact
import Bridge.IrreducibleAssembly

/-!
# Exact finite-precision uniform pushforward of skew-Hermitian Haar measure

Proves unconditionally (zero `sorry`, standard axioms only) that for every prime `p`,
cyclotomic level `k`, dimension `d`, and precision `m : ℕ`:

1. `SkewHermMod p k d m := SkewHerm p k d ⧸ skewHermPiPow p k d m` is a **finite** additive group.
2. For **every** left-translation-invariant Borel probability measure `μ` on `SkewHerm p k d`
   (under `cycloTopology p k`), the pushforward of `μ` along the quotient map
   `skewHermQuot p k d m : SkewHerm p k d →+ SkewHermMod p k d m` is the **exact uniform
   counting probability** on `SkewHermMod p k d m`.
3. `modPiPow p k m (skewCoker U)` depends (up to `CycloRing p k`-linear isomorphism) ONLY on
   `skewHermQuot p k d m U`, so for every isomorphism-invariant test `B₀`:
   `(μ {U | B₀ (modPiPow p k m (skewCoker U))}).toReal` is **independent of `μ`** and equals
   `uniformProb Set.univ (fun q => B₀ (skewCokerMod p k d m q))`.
4. **Measure-free reductions** `theoremJointHaar_of_finite_uniform_tv` and
   `theoremIrreducible_slice_of_finite_uniform_tv`: completely eliminate `Measure`, `μHaar`,
   `borel`, and `cycloTopology` from the finite-precision TV hypothesis of locked
   `Statement.TheoremJointHaar` and `Statement.TheoremIrreducible` (using canonical
   `skewHermHaar` from `Bridge.SkewHermCompact` to supply the internal witness automatically).
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology MeasureTheory
open scoped Classical ENNReal
open ECPoints.Statement ECPoints.Coef ECPoints.Curve

section FiniteModel

variable (p : Nat.Primes) (k d m : ℕ)

/-- Congruence subgroup `π^m · M_d(𝒪) ∩ SkewHerm p k d` inside `SkewHerm p k d`. -/
def skewHermPiPow :
    letI : Fact p.val.Prime := ⟨p.property⟩
    AddSubgroup (SkewHerm p k d) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  { carrier := {U | ∀ i j, (standard p.val k).C.π ^ m ∣ U.1 i j}
    zero_mem' := fun _ _ => dvd_zero _
    add_mem' := fun {_U _V} hU hV i j => dvd_add (hU i j) (hV i j)
    neg_mem' := fun {_U} hU i j => dvd_neg.mpr (hU i j) }

/-- Finite precision-`m` quotient group `SkewHerm p k d ⧸ (π^m)`. -/
abbrev SkewHermMod : Type :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  SkewHerm p k d ⧸ skewHermPiPow p k d m

/-- Quotient homomorphism `SkewHerm p k d →+ SkewHermMod p k d m`. -/
def skewHermQuot :
    letI : Fact p.val.Prime := ⟨p.property⟩
    SkewHerm p k d →+ SkewHermMod p k d m :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  QuotientAddGroup.mk' (skewHermPiPow p k d m)

theorem skewHermQuot_surjective :
    letI : Fact p.val.Prime := ⟨p.property⟩
    Function.Surjective (skewHermQuot p k d m) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  QuotientAddGroup.mk'_surjective (skewHermPiPow p k d m)

theorem skewHermQuot_eq_iff
    {U V : letI : Fact p.val.Prime := ⟨p.property⟩; SkewHerm p k d} :
    letI : Fact p.val.Prime := ⟨p.property⟩
    skewHermQuot p k d m U = skewHermQuot p k d m V ↔
      ∀ i j, (standard p.val k).C.π ^ m ∣ U.1 i j - V.1 i j := by
  have : Fact p.val.Prime := ⟨p.property⟩
  change QuotientAddGroup.mk U = QuotientAddGroup.mk V ↔ _
  rw [QuotientAddGroup.eq]
  constructor
  · intro h i j
    have hneg : -(U.1 i j - V.1 i j) = (-U + V).1 i j := by
      simp [sub_eq_add_neg, add_comm]
    exact dvd_neg.mp (hneg.symm ▸ h i j)
  · intro h i j
    have hneg : (-U + V).1 i j = -(U.1 i j - V.1 i j) := by
      simp [sub_eq_add_neg, add_comm]
    exact hneg.symm ▸ dvd_neg.mpr (h i j)

/-- `SkewHermMod p k d m` is finite (embeds into `Matrix (Fin d) (Fin d) (CycloQuot p k m)`). -/
theorem finite_skewHermMod : Finite (SkewHermMod p k d m) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let M := standard p.val k
  let π : CycloRing p k := M.C.π
  let f : SkewHerm p k d → Matrix (Fin d) (Fin d) (CycloQuot p k m) :=
    fun U i j => Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set (CycloRing p k))) (U.1 i j)
  let g : SkewHermMod p k d m → Matrix (Fin d) (Fin d) (CycloQuot p k m) :=
    Quotient.lift f (fun U V h => by
      have hsub : ∀ i j, π ^ m ∣ U.1 i j - V.1 i j := by
        have hq : skewHermQuot p k d m U = skewHermQuot p k d m V := Quotient.sound h
        exact (skewHermQuot_eq_iff p k d m).mp hq
      ext i j
      change Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set (CycloRing p k))) (U.1 i j) =
        Ideal.Quotient.mk _ (V.1 i j)
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact hsub i j)
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ heq
    obtain ⟨U, rfl⟩ := skewHermQuot_surjective p k d m q₁
    obtain ⟨V, rfl⟩ := skewHermQuot_surjective p k d m q₂
    rw [skewHermQuot_eq_iff p k d m]
    intro i j
    have hij := congrFun (congrFun heq i) j
    change Ideal.Quotient.mk (Ideal.span ({π ^ m} : Set (CycloRing p k))) (U.1 i j) =
      Ideal.Quotient.mk _ (V.1 i j) at hij
    rwa [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hij
  have : Finite (CycloQuot p k m) := finite_cycloQuot p k m
  have : Finite (Matrix (Fin d) (Fin d) (CycloQuot p k m)) := inferInstance
  exact Finite.of_injective g hg_inj

/-- Every fiber `(skewHermQuot p k d m) ⁻¹' {q}` is open (hence Borel measurable). -/
lemma isOpen_skewHermQuot_fiber (q : SkewHermMod p k d m) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    IsOpen ((skewHermQuot p k d m) ⁻¹' {q}) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  have : IsTopologicalRing (CycloRing p k) := cycloTopology_isTopologicalRing p k
  obtain ⟨U₀, rfl⟩ := skewHermQuot_surjective p k d m q
  let M := standard p.val k
  let I : Ideal (CycloRing p k) := Ideal.span ({M.C.π} : Set (CycloRing p k))
  have hIm_open : IsOpen ((I ^ m : Ideal (CycloRing p k)) : Set (CycloRing p k)) :=
    (isAdic_iff.mp (rfl : IsAdic I)).1 m
  have hpow : I ^ m = Ideal.span ({M.C.π ^ m} : Set (CycloRing p k)) := by
    simp [I, Ideal.span_singleton_pow]
  have hset :
      (skewHermQuot p k d m) ⁻¹' {skewHermQuot p k d m U₀} =
        ⋂ (idx : Fin d × Fin d),
          {U : SkewHerm p k d | U.1 idx.1 idx.2 - U₀.1 idx.1 idx.2 ∈
            ((I ^ m : Ideal (CycloRing p k)) : Set (CycloRing p k))} := by
    ext U
    simp only [Set.mem_preimage, Set.mem_singleton_iff, skewHermQuot_eq_iff, Set.mem_iInter,
      Prod.forall, SetLike.mem_coe, hpow, Ideal.mem_span_singleton]
    rfl
  rw [hset]
  refine isOpen_iInter_of_finite fun ⟨i, j⟩ => ?_
  have hcont : Continuous (fun U : SkewHerm p k d => U.1 i j - U₀.1 i j) :=
    Continuous.sub (f := fun U : SkewHerm p k d => U.1 i j) (g := fun _ => U₀.1 i j)
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
      continuous_const
  exact hIm_open.preimage hcont

/-- **Exact Uniform Pushforward Theorem:**
For **every** left-translation-invariant Borel probability measure `μ` on `SkewHerm p k d`
and every predicate `Q : SkewHermMod p k d m → Prop`,
`(μ {U | Q (skewHermQuot p k d m U)}).toReal = uniformProb Set.univ Q`. -/
theorem measure_skewHermQuot_preimage_eq_uniformProb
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
      Measure.IsAddLeftInvariant μ)
    (Q : SkewHermMod p k d m → Prop) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
    (μ {U : SkewHerm p k d | Q (skewHermQuot p k d m U)}).toReal =
      uniformProb (Set.univ : Set (SkewHermMod p k d m)) Q := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  have : BorelSpace (SkewHerm p k d) := ⟨rfl⟩
  have : IsProbabilityMeasure μ := hProb
  have : Measure.IsAddLeftInvariant μ := hInv
  have : Finite (SkewHermMod p k d m) := finite_skewHermMod p k d m
  have : Fintype (SkewHermMod p k d m) := Fintype.ofFinite _
  let fib : SkewHermMod p k d m → Set (SkewHerm p k d) :=
    fun q => (skewHermQuot p k d m) ⁻¹' {q}
  have hfib_meas : ∀ q, MeasurableSet (fib q) := fun q =>
    (isOpen_skewHermQuot_fiber p k d m q).measurableSet
  have hfib_disj : Pairwise (Function.onFun Disjoint fib) := by
    intro q₁ q₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro U h1 h2
    exact hne (h1.symm.trans h2)
  -- All fibers have equal `μ`-measure by left-translation invariance.
  have hfib_eq : ∀ q : SkewHermMod p k d m, μ (fib q) = μ (fib 0) := by
    intro q
    obtain ⟨U₀, rfl⟩ := skewHermQuot_surjective p k d m q
    have hpre : fib (skewHermQuot p k d m U₀) = (fun U => (-U₀) + U) ⁻¹' (fib 0) := by
      ext U
      simp only [fib, Set.mem_preimage, Set.mem_singleton_iff, map_add, map_neg]
      constructor
      · intro h; rw [h, neg_add_cancel]
      · intro h; exact (neg_add_eq_zero.mp h).symm
    rw [hpre]
    exact MeasureTheory.measure_preimage_add μ (-U₀) (fib 0)
  -- Sum over all `q` gives `1 = |SkewHermMod| * μ (fib 0)`.
  have huniv : (Set.univ : Set (SkewHerm p k d)) = ⋃ q ∈ (Finset.univ : Finset (SkewHermMod p k d m)), fib q := by
    ext U
    simp [fib]
  have htot : (Fintype.card (SkewHermMod p k d m) : ℝ≥0∞) * μ (fib 0) = 1 := by
    calc
      (Fintype.card (SkewHermMod p k d m) : ℝ≥0∞) * μ (fib 0)
          = ∑ _q ∈ (Finset.univ : Finset (SkewHermMod p k d m)), μ (fib 0) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ q ∈ (Finset.univ : Finset (SkewHermMod p k d m)), μ (fib q) :=
            Finset.sum_congr rfl fun q _ => (hfib_eq q).symm
      _ = μ (⋃ q ∈ (Finset.univ : Finset (SkewHermMod p k d m)), fib q) :=
            (measure_biUnion_finset (fun q₁ _ q₂ _ hne => hfib_disj hne)
              fun q _ => hfib_meas q).symm
      _ = μ Set.univ := by rw [← huniv]
      _ = 1 := measure_univ
  -- Express `{U | Q (skewHermQuot U)}` as finite disjoint union of fibers over `{q | Q q}`.
  let S_Q : Finset (SkewHermMod p k d m) := Finset.univ.filter Q
  have hset_Q :
      {U : SkewHerm p k d | Q (skewHermQuot p k d m U)} =
        ⋃ q ∈ S_Q, fib q := by
    ext U
    simp [S_Q, fib]
  have hmeas_Q :
      μ {U : SkewHerm p k d | Q (skewHermQuot p k d m U)} =
        (S_Q.card : ℝ≥0∞) * μ (fib 0) := by
    rw [hset_Q, measure_biUnion_finset (fun q₁ _ q₂ _ hne => hfib_disj hne)
      fun q _ => hfib_meas q]
    calc
      ∑ q ∈ S_Q, μ (fib q) = ∑ _q ∈ S_Q, μ (fib 0) :=
        Finset.sum_congr rfl fun q _ => hfib_eq q
      _ = (S_Q.card : ℝ≥0∞) * μ (fib 0) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Compute `.toReal` and match `uniformProb Set.univ Q`.
  have hcard_pos : (0 : ℝ) < (Fintype.card (SkewHermMod p k d m) : ℝ) := by
    have : Nonempty (SkewHermMod p k d m) := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  have hfib0_real : (μ (fib 0)).toReal = 1 / (Fintype.card (SkewHermMod p k d m) : ℝ) := by
    have h1 := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at h1
    rw [eq_div_iff hcard_pos.ne', mul_comm]
    exact h1
  have hQ_real :
      (μ {U : SkewHerm p k d | Q (skewHermQuot p k d m U)}).toReal =
        (S_Q.card : ℝ) / (Fintype.card (SkewHermMod p k d m) : ℝ) := by
    rw [hmeas_Q, ENNReal.toReal_mul, ENNReal.toReal_natCast, hfib0_real, mul_one_div]
  rw [hQ_real, uniformProb_eq_finset_card_div Set.finite_univ Q]
  have hfin_univ : Set.finite_univ.toFinset = (Finset.univ : Finset (SkewHermMod p k d m)) := by
    ext q; simp
  rw [hfin_univ, Finset.card_univ]

/-- Entrywise reduction modulo `Ideal.span {piPow p k m}` on `SkewHerm p k d`
(matches `ECPoints.Conductor.HaarFinite.skewCokerModEquiv`). -/
def skewHermReduce :
    letI : Fact p.val.Prime := ⟨p.property⟩
    SkewHerm p k d →
      Matrix (Fin d) (Fin d)
        (CycloRing p k ⧸ Ideal.span ({piPow p k m} : Set (CycloRing p k))) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  fun U => U.1.map (Ideal.Quotient.mk (Ideal.span ({piPow p k m} : Set (CycloRing p k))))

theorem skewHermReduce_eq_iff
    {U V : letI : Fact p.val.Prime := ⟨p.property⟩; SkewHerm p k d} :
    letI : Fact p.val.Prime := ⟨p.property⟩
    skewHermReduce p k d m U = skewHermReduce p k d m V ↔
      skewHermQuot p k d m U = skewHermQuot p k d m V := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [skewHermQuot_eq_iff p k d m]
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    change Ideal.Quotient.mk (Ideal.span ({piPow p k m} : Set (CycloRing p k))) (U.1 i j) =
      Ideal.Quotient.mk _ (V.1 i j) at hij
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hij
    exact hij
  · intro h
    ext i j
    change Ideal.Quotient.mk (Ideal.span ({piPow p k m} : Set (CycloRing p k))) (U.1 i j) =
      Ideal.Quotient.mk _ (V.1 i j)
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact h i j

/-- Explicit bijection between the quotient group `SkewHermMod p k d m` and the image
`Set.range (skewHermReduce p k d m)` of entrywise reduction mod `Ideal.span {piPow p k m}`. -/
def skewHermModEquivRange :
    letI : Fact p.val.Prime := ⟨p.property⟩
    SkewHermMod p k d m ≃ Set.range (skewHermReduce p k d m) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  let toFun : SkewHermMod p k d m → Set.range (skewHermReduce p k d m) :=
    Quotient.lift (fun U => ⟨skewHermReduce p k d m U, ⟨U, rfl⟩⟩) (fun U V h =>
      Subtype.ext ((skewHermReduce_eq_iff p k d m).mpr (Quotient.sound h)))
  have hbij : Function.Bijective toFun := by
    constructor
    · intro q₁ q₂ h
      obtain ⟨U, rfl⟩ := skewHermQuot_surjective p k d m q₁
      obtain ⟨V, rfl⟩ := skewHermQuot_surjective p k d m q₂
      exact (skewHermReduce_eq_iff p k d m).mp (congrArg Subtype.val h)
    · rintro ⟨M, U, rfl⟩
      exact ⟨skewHermQuot p k d m U, rfl⟩
  Equiv.ofBijective toFun hbij

@[simp]
theorem skewHermModEquivRange_apply
    (U : letI : Fact p.val.Prime := ⟨p.property⟩; SkewHerm p k d) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    (skewHermModEquivRange p k d m (skewHermQuot p k d m U)).1 = skewHermReduce p k d m U :=
  rfl

/-- The image `Set.range (skewHermReduce p k d m)` is finite. -/
theorem finite_skewHermReduce_range :
    letI : Fact p.val.Prime := ⟨p.property⟩
    (Set.range (skewHermReduce p k d m)).Finite := by
  have : Fact p.val.Prime := ⟨p.property⟩
  have : Finite (SkewHermMod p k d m) := finite_skewHermMod p k d m
  exact Set.finite_coe_iff.mp (Finite.of_equiv _ (skewHermModEquivRange p k d m))

/-- **Exact Uniform Pushforward Law on the Entrywise Reduction Image (`Set.range (skewHermReduce)`):**
For every left-translation-invariant Borel probability measure `μ` on `SkewHerm p k d` and every
predicate `Q` on `Matrix (Fin d) (Fin d) (CycloRing p k ⧸ Ideal.span {piPow p k m})`,
`(μ {U | Q (skewHermReduce p k d m U)}).toReal = uniformProb (Set.range (skewHermReduce p k d m)) Q`. -/
theorem measure_skewHermReduce_preimage_eq_uniformProb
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
      Measure.IsAddLeftInvariant μ)
    (Q : (letI : Fact p.val.Prime := ⟨p.property⟩
      Matrix (Fin d) (Fin d)
        (CycloRing p k ⧸ Ideal.span ({piPow p k m} : Set (CycloRing p k)))) → Prop) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
    (μ {U : SkewHerm p k d | Q (skewHermReduce p k d m U)}).toReal =
      uniformProb (Set.range (skewHermReduce p k d m)) Q := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  let e := skewHermModEquivRange p k d m
  let Q' : SkewHermMod p k d m → Prop := fun q => Q (e q).1
  have hset :
      {U : SkewHerm p k d | Q (skewHermReduce p k d m U)} =
        {U : SkewHerm p k d | Q' (skewHermQuot p k d m U)} := by
    ext U
    rfl
  rw [hset, measure_skewHermQuot_preimage_eq_uniformProb p k d m μ hProb hInv Q']
  unfold uniformProb
  have hS : (Set.univ : Set (SkewHermMod p k d m)) ≃ Set.range (skewHermReduce p k d m) :=
    (Equiv.Set.univ _).trans e
  have hP :
      {x : (Set.univ : Set (SkewHermMod p k d m)) | Q' x.1} ≃
        {y : Set.range (skewHermReduce p k d m) | Q y.1} :=
    { toFun := fun x => ⟨e x.1.1, x.2⟩
      invFun := fun y => ⟨⟨e.symm y.1, trivial⟩, by
        change Q (e (e.symm y.1)).1
        rw [e.apply_symm_apply]
        exact y.2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (e.symm_apply_apply x.1.1))
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  rw [Nat.card_congr hS, Nat.card_congr hP]

/-- Pointwise fiber measure on `Set.range (skewHermReduce p k d m)`: every element `M` in the
image has exact `μ`-preimage measure `(Nat.card (Set.range (skewHermReduce p k d m)))⁻¹`. -/
theorem measure_skewHermReduce_fiber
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
      Measure.IsAddLeftInvariant μ)
    {M : letI : Fact p.val.Prime := ⟨p.property⟩
      Matrix (Fin d) (Fin d)
        (CycloRing p k ⧸ Ideal.span ({piPow p k m} : Set (CycloRing p k)))}
    (hM : letI : Fact p.val.Prime := ⟨p.property⟩
      M ∈ Set.range (skewHermReduce p k d m)) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
    (μ {U : SkewHerm p k d | skewHermReduce p k d m U = M}).toReal =
      1 / (Nat.card (Set.range (skewHermReduce p k d m)) : ℝ) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  rw [measure_skewHermReduce_preimage_eq_uniformProb p k d m μ hProb hInv (fun N => N = M)]
  unfold uniformProb
  have hcard1 : Nat.card {x : Set.range (skewHermReduce p k d m) | x.1 = M} = 1 := by
    have huniq : Unique {x : Set.range (skewHermReduce p k d m) | x.1 = M} :=
      { default := ⟨⟨M, hM⟩, rfl⟩
        uniq := fun z => Subtype.ext (Subtype.ext z.2) }
    exact Nat.card_unique
  rw [hcard1, Nat.cast_one]

/-- Choosing a representative of a precision-`m` class in `SkewHermMod p k d m` gives a
canonical `𝒪`-module `skewCokerMod p k d m q := modPiPow p k m (skewCoker (rep q))`. -/
abbrev skewCokerMod (q : SkewHermMod p k d m) : Type :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  modPiPow p k m (skewCoker (Function.surjInv (skewHermQuot_surjective p k d m) q))

/-- `modPiPow p k m (skewCoker U)` depends (up to `CycloRing p k`-linear isomorphism) ONLY on
the precision-`m` class `skewHermQuot p k d m U`. -/
theorem modPiPow_skewCoker_iso_of_quot_eq
    {U V : letI : Fact p.val.Prime := ⟨p.property⟩; SkewHerm p k d}
    (hUV : letI : Fact p.val.Prime := ⟨p.property⟩
      skewHermQuot p k d m U = skewHermQuot p k d m V) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    SameIsoClass (R := CycloRing p k)
      (modPiPow p k m (skewCoker U)) (modPiPow p k m (skewCoker V)) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let M := standard p.val k
  let π : CycloRing p k := M.C.π
  let J : Submodule (CycloRing p k) (Fin d → CycloRing p k) :=
    Ideal.span ({piPow p k m} : Set (CycloRing p k)) •
      (⊤ : Submodule (CycloRing p k) (Fin d → CycloRing p k))
  -- Identify `modPiPow p k m (skewCoker W)` with `(Fin d → 𝒪) ⧸ (range W.1.mulVecLin ⊔ J)`.
  have hiso : ∀ W : SkewHerm p k d,
      Nonempty (modPiPow p k m (skewCoker W) ≃ₗ[CycloRing p k]
        ((Fin d → CycloRing p k) ⧸ (LinearMap.range W.1.mulVecLin ⊔ J))) := by
    intro W
    let K := LinearMap.range W.1.mulVecLin
    have hmap :
        (K ⊔ J).map K.mkQ =
          Ideal.span ({piPow p k m} : Set (CycloRing p k)) •
            (⊤ : Submodule (CycloRing p k) (skewCoker W)) := by
      rw [Submodule.map_sup]
      simp only [J]
      ext q
      constructor
      · intro hq
        rcases Submodule.mem_sup.mp hq with ⟨a, ha, b, hb, rfl⟩
        -- `a ∈ K.map K.mkQ = ⊥`
        have ha0 : a = 0 := by
          rcases Submodule.mem_map.mp ha with ⟨x, hx, rfl⟩
          exact (Submodule.Quotient.mk_eq_zero K).mpr hx
        subst ha0
        rw [zero_add]
        rcases Submodule.mem_map.mp hb with ⟨x, hx, rfl⟩
        rw [Submodule.ideal_span_singleton_smul] at hx ⊢
        rcases hx with ⟨v, _, rfl⟩
        exact ⟨K.mkQ v, Submodule.mem_top, by simp⟩
      · intro hq
        rw [Submodule.ideal_span_singleton_smul] at hq
        rcases hq with ⟨x, _, rfl⟩
        induction x using Submodule.Quotient.induction_on with
        | _ v =>
          refine Submodule.mem_sup_right ?_
          refine Submodule.mem_map.mpr ⟨piPow p k m • v, ?_, by simp⟩
          exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
    have hle : K ≤ K ⊔ J := le_sup_left
    let e := Submodule.quotientQuotientEquivQuotient K (K ⊔ J) hle
    exact ⟨(Submodule.quotEquivOfEq _ _ hmap.symm).trans e⟩
  -- Show `range U.1.mulVecLin ⊔ J = range V.1.mulVecLin ⊔ J` from `hUV`.
  have hdvd : ∀ i j, π ^ m ∣ U.1 i j - V.1 i j := (skewHermQuot_eq_iff p k d m).mp hUV
  have hsup_eq :
      LinearMap.range U.1.mulVecLin ⊔ J = LinearMap.range V.1.mulVecLin ⊔ J := by
    have hdiff_mem : ∀ w : Fin d → CycloRing p k, U.1.mulVec w - V.1.mulVec w ∈ J := by
      intro w
      choose Q hQ using hdvd
      let u : Fin d → CycloRing p k := fun i => ∑ j : Fin d, Q i j * w j
      have heq : U.1.mulVec w - V.1.mulVec w = piPow p k m • u := by
        ext i
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, u,
          Finset.mul_sum, ← Finset.sum_sub_distrib, piPow]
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
  obtain ⟨eU⟩ := hiso U
  obtain ⟨eV⟩ := hiso V
  exact ⟨eU.trans ((Submodule.quotEquivOfEq _ _ hsup_eq).trans eV.symm)⟩

/-- **Haar-to-Finite-Uniform Evaluation Identity:**
For every translation-invariant Borel probability measure `μ` on `SkewHerm p k d` and every
isomorphism-invariant predicate `B₀`,
`(μ {U | B₀ (modPiPow p k m (skewCoker U))}).toReal = uniformProb Set.univ (fun q => B₀ (skewCokerMod p k d m q))`. -/
theorem measure_modPiPow_skewCoker_eq_uniformProb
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
      Measure.IsAddLeftInvariant μ)
    (B₀ : (M : Type) → [AddCommGroup M] → [Module (CycloRing p k) M] → Prop)
    (hIso : ∀ (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
      (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
      SameIsoClass (R := CycloRing p k) M N → (B₀ M ↔ B₀ N)) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
    letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
    (μ {U : SkewHerm p k d | B₀ (modPiPow p k m (skewCoker U))}).toReal =
      uniformProb (Set.univ : Set (SkewHermMod p k d m)) (fun q => B₀ (skewCokerMod p k d m q)) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  have hset :
      {U : SkewHerm p k d | B₀ (modPiPow p k m (skewCoker U))} =
        {U : SkewHerm p k d | B₀ (skewCokerMod p k d m (skewHermQuot p k d m U))} := by
    ext U
    refine hIso _ _ ?_
    refine modPiPow_skewCoker_iso_of_quot_eq p k d m ?_
    exact (Function.surjInv_eq (skewHermQuot_surjective p k d m) (skewHermQuot p k d m U)).symm
  rw [hset]
  exact measure_skewHermQuot_preimage_eq_uniformProb p k d m μ hProb hInv
    (fun q => B₀ (skewCokerMod p k d m q))

end FiniteModel

/-! ## Measure-free reductions of `TheoremJointHaar` and `TheoremIrreducible` -/

section MeasureFreeAssembly

variable {G : Type} [CommGroup G] [Fintype G]

/-- **Measure-Free `TheoremJointHaar` Reduction:**
Proves locked `Statement.TheoremJointHaar E p G` (quantifying over ALL translation-invariant
Borel probability measures `μHaar`) from purely finite combinatorial total-variation convergence
to the uniform distribution on the finite group `SkewHermMod p k d m`! -/
theorem theoremJointHaar_of_finite_uniform_tv
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hNE : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty)
    (hFG : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1)) (φ : MarkedExt G),
      let tw := twist φ
      letI := tw.dualMod
      Module.Finite (CycloRing p k) (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))
    (hTight : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
      (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (ε : ℝ), 0 < ε → ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
        uniformProb (MarkedSpace G X) (fun φ =>
          let tw := twist φ
          letI := tw.dualMod
          D < residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) < ε)
    (hFinUnif : ∀ (k : ℕ)
      (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (d m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ (B₀ : LocalProfile E p k →
          (M : Type) → [AddCommGroup M] → [Module (CycloRing p k) M] → Prop)
        (_hIso₀ : ∀ prof (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
          (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
          SameIsoClass (R := CycloRing p k) M N → (B₀ prof M ↔ B₀ prof N)),
        let act_d :=
          uniformProb (MarkedSpace G X) (fun φ =>
            let tw := twist φ
            letI := tw.dualMod
            residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) = d ∧
            B₀ (profileOf E p k (ℓ.comp φ.1))
              (modPiPow p k m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)))
        let mod_d :=
          uniformExpect (MarkedSpace G X) (fun φ =>
            let tw := twist φ
            letI := tw.dualMod
            if residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) = d then
              uniformProb (Set.univ : Set (SkewHermMod p k d m))
                (fun q => B₀ (profileOf E p k (ℓ.comp φ.1)) (skewCokerMod p k d m q))
            else 0)
        |act_d - mod_d| < ε) :
    TheoremJointHaar E p G := by
  refine theoremJointHaar_of_finite_precision E p hp hKW hNE hFG hTight ?_
  intro k μHaar hHaar ℓ hℓ twist d m ε hε
  filter_upwards [hFinUnif k ℓ hℓ twist d m ε hε] with X hX B₀ hIso₀
  have hmod_eq :
      uniformExpect (MarkedSpace G X) (fun φ =>
        let tw := twist φ
        letI := tw.dualMod
        if residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) = d then
          (μHaar d {U : SkewHerm p k d |
            B₀ (profileOf E p k (ℓ.comp φ.1)) (modPiPow p k m (skewCoker U))}).toReal
        else 0) =
      uniformExpect (MarkedSpace G X) (fun φ =>
        let tw := twist φ
        letI := tw.dualMod
        if residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) = d then
          uniformProb (Set.univ : Set (SkewHermMod p k d m))
            (fun q => B₀ (profileOf E p k (ℓ.comp φ.1)) (skewCokerMod p k d m q))
        else 0) := by
    congr 1
    ext φ
    dsimp only
    split_ifs
    · exact measure_modPiPow_skewCoker_eq_uniformProb p k d m (μHaar d) (hHaar d).1 (hHaar d).2
        (B₀ (profileOf E p k (ℓ.comp φ.1))) (hIso₀ _)
    · rfl
  rw [hmod_eq]
  exact hX B₀ hIso₀

/-- **Measure-Free Unified `TheoremIrreducible` Slice Assembly:**
Supplies canonical `skewHermHaar` internally (via `Bridge.SkewHermCompact`), discharges `hAS`
and `hHaarTail` unconditionally (via `Bridge.SkewHermHaar`), and reduces all three conjuncts
of locked `Statement.TheoremIrreducible` to purely finite uniform TV convergence on
`SkewHermMod p k d m` + `ConductorSieveHyp` + `SAV.Corollary1_10` + cyclic-orbit rank
decomposition + `C_p` exponential moment bound! -/
theorem theoremIrreducible_slice_of_finite_uniform_tv
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
    (hi : (residual E p).IsIrreducible)
    (hGp : IsPGroup p.val G)
    (hCor10 : SAV.Corollary1_10)
    (hSieve : ConductorSieveHyp G)
    (hFG : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1)) (φ : MarkedExt G),
      let tw := twist φ
      letI := tw.dualMod
      Module.Finite (CycloRing p k) (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))
    (hTight : ∀ (k : ℕ) (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
      (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (ε : ℝ), 0 < ε → ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
        uniformProb (MarkedSpace G X) (fun φ =>
          let tw := twist φ
          letI := tw.dualMod
          D < residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) < ε)
    (hFinUnif : ∀ (k : ℕ)
      (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (_hℓ : Function.Surjective ℓ)
      (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))
      (d m : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ X : ℝ in atTop,
      ∀ (B₀ : LocalProfile E p k →
          (M : Type) → [AddCommGroup M] → [Module (CycloRing p k) M] → Prop)
        (_hIso₀ : ∀ prof (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
          (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
          SameIsoClass (R := CycloRing p k) M N → (B₀ prof M ↔ B₀ prof N)),
        let act_d :=
          uniformProb (MarkedSpace G X) (fun φ =>
            let tw := twist φ
            letI := tw.dualMod
            residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) = d ∧
            B₀ (profileOf E p k (ℓ.comp φ.1))
              (modPiPow p k m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)))
        let mod_d :=
          uniformExpect (MarkedSpace G X) (fun φ =>
            let tw := twist φ
            letI := tw.dualMod
            if residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) = d then
              uniformProb (Set.univ : Set (SkewHermMod p k d m))
                (fun q => B₀ (profileOf E p k (ℓ.comp φ.1)) (skewCokerMod p k d m q))
            else 0)
        |act_d - mod_d| < ε)
    {ι : Type*} (I : Finset ι)
    (ks : ι → ℕ)
    (ℓs : ∀ i, G →* Multiplicative (ZMod (p.val ^ (ks i + 1))))
    (hℓs : ∀ i, Function.Surjective (ℓs i))
    (twists : ∀ i (φ : MarkedExt G), CyclotomicTwistData E p (ks i) ((ℓs i).comp φ.1))
    (hDecomp : ∀ φ : MarkedExt G,
      (∀ i ∈ I,
        let tw := twists i φ
        letI := tw.dualMod
        ∃ m : ℕ, KilledByPiPow p (ks i) m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) →
      Module.rank ℤ ((variety E).Point (fixedField φ)) = Module.rank ℤ ((variety E).Point ℚ))
    (hCpExp : Nonempty (G ≃* Multiplicative (ZMod p.val)) →
      TheoremSimultaneousStability E p G →
      TheoremCyclicExpMoments E p) :
    TheoremSimultaneousStability E p G ∧
    (Nonempty (G ≃* Multiplicative (ZMod p.val)) → TheoremCyclicExpMoments E p) ∧
    TheoremJointHaar E p G := by
  have hJoint : TheoremJointHaar E p G :=
    theoremJointHaar_of_finite_uniform_tv E p hp hSieve.kw hSieve.nonempty hFG hTight hFinUnif
  have hStab : TheoremSimultaneousStability E p G :=
    theoremSimultaneousStability_of_jointHaar_unconditional_haar E p hp hi hGp hCor10 hSieve
      hJoint I ks
      (fun i d => skewHermHaar p (ks i) d)
      (fun i d => skewHermHaar_spec p (ks i) d)
      ℓs hℓs twists hDecomp
  exact ⟨hStab, fun hCp => hCpExp hCp hStab, hJoint⟩

end MeasureFreeAssembly

end ECPoints.Conductor

#print axioms ECPoints.Conductor.finite_skewHermMod
#print axioms ECPoints.Conductor.finite_skewHermReduce_range
#print axioms ECPoints.Conductor.skewHermModEquivRange
#print axioms ECPoints.Conductor.measure_skewHermQuot_preimage_eq_uniformProb
#print axioms ECPoints.Conductor.measure_skewHermReduce_preimage_eq_uniformProb
#print axioms ECPoints.Conductor.measure_skewHermReduce_fiber
#print axioms ECPoints.Conductor.modPiPow_skewCoker_iso_of_quot_eq
#print axioms ECPoints.Conductor.measure_modPiPow_skewCoker_eq_uniformProb
#print axioms ECPoints.Conductor.theoremJointHaar_of_finite_uniform_tv
#print axioms ECPoints.Conductor.theoremIrreducible_slice_of_finite_uniform_tv
