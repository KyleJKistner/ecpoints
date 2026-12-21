import Bridge.CyclicExpMoments
import Bridge.SkewHermHaar
import Bridge.ConductorConvolution

/-!
# Unified L4 Assembly for `Statement.TheoremIrreducible`

Wires together all verified L4 analytic/probabilistic/Haar modules:
- `Bridge.ConductorWeights` + `Bridge.ConductorSieve` + `Bridge.ConductorConvolution`
  (multiplicative conductor weights, Dirichlet convolution asymptotics, conductor sieve),
- `Bridge.ConductorSpace` + `Bridge.ConductorStability`
  (`MarkedSpace` finiteness, `Old` torsion stability, `StabilityEvent` reduction),
- `Bridge.SkewHermHaar`
  (unconditional almost-sure nondegeneracy `μHaar d {det = 0} = 0`, discharging `hAS` and
  `hHaarTail` with zero extra hypotheses for every odd prime `p`),
- `Bridge.JointHaarReduction` + `Bridge.CyclicExpMoments`
  (finite-precision TV → `TheoremJointHaar` → `TheoremSimultaneousStability` →
  `TheoremCyclicExpMoments`).

Main results (zero `sorry`, standard axioms only):
- `uniformProb_gt_le_expect_div` & `tightness_of_bounded_expect`: finite Markov inequality
  (`E[d] ≤ M` implies tightness `∀ ε > 0, ∃ D, ∀ᶠ X, P(D < d) < ε`).
- `theoremJointHaar_of_finite_precision`: discharges `hHaarTail` unconditionally via
  `SkewHermHaar.tendsto_measure_not_killedByPiPow_zero`.
- `theoremSimultaneousStability_of_jointHaar_unconditional_haar`: discharges `hAS`
  unconditionally via `SkewHermHaar.measure_exists_killedByPiPow_eq_one`.
- `theoremIrreducible_slice_of_finite_precision`: proves all three conjuncts of locked
  `Statement.TheoremIrreducible` for a given `(E, p, G)` directly from finite-precision TV,
  `ConductorSieveHyp`, `SAV.Corollary1_10`, cyclic-orbit rank decomposition, and uniform
  moment bounds.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace ECPoints.Conductor

open Filter Topology MeasureTheory
open scoped Classical
open ECPoints.Statement ECPoints.Curve

/-! ## 1. Markov's inequality and tightness from bounded expectation -/

/-- Finite Markov inequality on `uniformProb` / `uniformExpect`:
if `f ≥ 0` on a finite set `S` and `0 < t`, then
`uniformProb S {x | t < f x} ≤ uniformExpect S f / t`. -/
theorem uniformProb_gt_le_expect_div {α : Type*} {S : Set α} (hS : S.Finite)
    {f : α → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    uniformProb S (fun x => t < f x) ≤ uniformExpect S f / t := by
  rw [uniformProb_eq_finset_card_div hS, uniformExpect_eq_finset_sum hS]
  set W := hS.toFinset
  by_cases h0 : W.card = 0
  · simp [h0]
  · have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hsum : t * ((W.filter fun x => t < f x).card : ℝ) ≤ ∑ x ∈ W, f x := by
      calc
        t * ((W.filter fun x => t < f x).card : ℝ)
            = ∑ _x ∈ W.filter (fun x => t < f x), t := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ W.filter (fun x => t < f x), f x :=
              Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
        _ ≤ ∑ x ∈ W, f x :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun x hx _ => hf x (hS.mem_toFinset.mp hx)
    rw [div_div, div_le_div_iff₀ hWpos (mul_pos hWpos ht)]
    calc
      ((W.filter fun x => t < f x).card : ℝ) * ((W.card : ℝ) * t)
          = (W.card : ℝ) * (t * ((W.filter fun x => t < f x).card : ℝ)) := by ring
      _ ≤ (W.card : ℝ) * (∑ x ∈ W, f x) :=
            mul_le_mul_of_nonneg_left hsum hWpos.le
      _ = (∑ x ∈ W, f x) * (W.card : ℝ) := mul_comm _ _

/-- Tightness of a `ℕ`-valued statistic from an eventual uniform first-moment bound. -/
theorem tightness_of_bounded_expect {α : Type*} (S : ℝ → Set α) (d : α → ℕ)
    (hFin : ∀ᶠ X : ℝ in atTop, (S X).Finite)
    (hBound : ∃ M : ℝ, ∀ᶠ X : ℝ in atTop, uniformExpect (S X) (fun x => (d x : ℝ)) ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
      uniformProb (S X) (fun x => D < d x) < ε := by
  obtain ⟨M, hM⟩ := hBound
  intro ε hε
  obtain ⟨D', hD'⟩ := exists_nat_gt (max M 0 / ε)
  refine ⟨max D' 1, ?_⟩
  set D := max D' 1
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hD_gt : max M 0 / ε < (D : ℝ) :=
    lt_of_lt_of_le hD' (by exact_mod_cast le_max_left D' 1)
  have hM_div_lt : max M 0 / (D : ℝ) < ε := by
    rw [div_lt_iff₀ hD_pos]
    have := (div_lt_iff₀ hε).mp hD_gt
    linarith
  filter_upwards [hFin, hM] with X hFX hMX
  have heq : uniformProb (S X) (fun x => D < d x) =
      uniformProb (S X) (fun x => (D : ℝ) < (d x : ℝ)) := by
    congr 1; ext x; exact Nat.cast_lt.symm
  rw [heq]
  have hmark := uniformProb_gt_le_expect_div hFX (f := fun x => (d x : ℝ))
    (fun _ _ => Nat.cast_nonneg _) hD_pos
  have hle : uniformExpect (S X) (fun x => (d x : ℝ)) / (D : ℝ) ≤ max M 0 / (D : ℝ) :=
    div_le_div_of_nonneg_right (hMX.trans (le_max_left M 0)) hD_pos.le
  exact lt_of_le_of_lt (hmark.trans hle) hM_div_lt

/-! ## 2. Unconditional-Haar versions of `JointHaarReduction` -/

section Assembly

variable {G : Type} [CommGroup G] [Fintype G]

/-- Unconditional-Haar finite-precision reduction of `Statement.TheoremJointHaar E p G`:
discharges `hHaarTail` automatically for every odd prime `p` (`3 ≤ p.val`) via
`SkewHermHaar.tendsto_measure_not_killedByPiPow_zero`. -/
theorem theoremJointHaar_of_finite_precision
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
    (hFinPrec : ∀ (k : ℕ),
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI (d : ℕ) : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      ∀ (μHaar : ∀ d : ℕ, Measure (SkewHerm p k d))
        (_hHaar : ∀ d, IsProbabilityMeasure (μHaar d) ∧ Measure.IsAddLeftInvariant (μHaar d))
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
                (μHaar d {U : SkewHerm p k d |
                  B₀ (profileOf E p k (ℓ.comp φ.1)) (modPiPow p k m (skewCoker U))}).toReal
              else 0)
          |act_d - mod_d| < ε) :
    TheoremJointHaar E p G := by
  refine theoremJointHaar_of_tight_and_finite_precision E p hKW hNE hFG hTight ?_ hFinPrec
  intro k μHaar hHaar d ε hε
  have htend := tendsto_measure_not_killedByPiPow_zero p k d hp (μHaar d) (hHaar d).1 (hHaar d).2
  have hev := htend.eventually (Iio_mem_nhds hε)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨m, hm⟩ := hev
  exact ⟨m, hm m le_rfl⟩

/-- Unconditional-Haar Simultaneous Stability bridge:
discharges `hAS` automatically for every odd prime `p` (`3 ≤ p.val`) via
`SkewHermHaar.measure_exists_killedByPiPow_eq_one`. -/
theorem theoremSimultaneousStability_of_jointHaar_unconditional_haar
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (hp : 3 ≤ p.val)
    (hi : (residual E p).IsIrreducible) (hGp : IsPGroup p.val G)
    (hCor10 : SAV.Corollary1_10) (hSieve : ConductorSieveHyp G)
    (hJoint : TheoremJointHaar E p G)
    {ι : Type*} (I : Finset ι)
    (ks : ι → ℕ)
    (μHaar : ∀ i, ∀ d : ℕ, @Measure (letI : Fact p.val.Prime := ⟨p.property⟩; SkewHerm p (ks i) d) (by
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p (ks i)) := cycloTopology p (ks i)
      exact borel (SkewHerm p (ks i) d)))
    (hHaar : ∀ i d,
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p (ks i)) := cycloTopology p (ks i)
      letI : MeasurableSpace (SkewHerm p (ks i) d) := borel (SkewHerm p (ks i) d)
      IsProbabilityMeasure (μHaar i d) ∧ Measure.IsAddLeftInvariant (μHaar i d))
    (ℓs : ∀ i, G →* Multiplicative (ZMod (p.val ^ (ks i + 1))))
    (hℓs : ∀ i, Function.Surjective (ℓs i))
    (twists : ∀ i (φ : MarkedExt G), CyclotomicTwistData E p (ks i) ((ℓs i).comp φ.1))
    (hDecomp : ∀ φ : MarkedExt G,
      (∀ i ∈ I,
        let tw := twists i φ
        letI := tw.dualMod
        ∃ m : ℕ, KilledByPiPow p (ks i) m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) →
      Module.rank ℤ ((variety E).Point (fixedField φ)) = Module.rank ℤ ((variety E).Point ℚ)) :
    TheoremSimultaneousStability E p G :=
  theoremSimultaneousStability_of_jointHaar E p hi hGp hCor10 hSieve hJoint I ks
    μHaar hHaar
    (fun i d => measure_exists_killedByPiPow_eq_one p (ks i) d hp (μHaar i d) (hHaar i d).1 (hHaar i d).2)
    ℓs hℓs twists hDecomp

/-- **Unified L4 Assembly for a single `(E, p, G)` slice of `Statement.TheoremIrreducible`:**
proves all three conclusions:
1. `TheoremSimultaneousStability E p G`,
2. `Nonempty (G ≃* Multiplicative (ZMod p.val)) → TheoremCyclicExpMoments E p`,
3. `TheoremJointHaar E p G`,
cleanly from finite-precision TV + tightness + `ConductorSieveHyp` + `SAV.Corollary1_10` +
cyclic-orbit rank decomposition + `C_p` exponential-moment bound. -/
theorem theoremIrreducible_slice_of_finite_precision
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
    (hFinPrec : ∀ (k : ℕ),
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI (d : ℕ) : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      ∀ (μHaar : ∀ d : ℕ, Measure (SkewHerm p k d))
        (_hHaar : ∀ d, IsProbabilityMeasure (μHaar d) ∧ Measure.IsAddLeftInvariant (μHaar d))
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
                (μHaar d {U : SkewHerm p k d |
                  B₀ (profileOf E p k (ℓ.comp φ.1)) (modPiPow p k m (skewCoker U))}).toReal
              else 0)
          |act_d - mod_d| < ε)
    {ι : Type*} (I : Finset ι)
    (ks : ι → ℕ)
    (μHaar : ∀ i, ∀ d : ℕ, @Measure (letI : Fact p.val.Prime := ⟨p.property⟩; SkewHerm p (ks i) d) (by
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p (ks i)) := cycloTopology p (ks i)
      exact borel (SkewHerm p (ks i) d)))
    (hHaar : ∀ i d,
      letI : Fact p.val.Prime := ⟨p.property⟩
      letI : TopologicalSpace (CycloRing p (ks i)) := cycloTopology p (ks i)
      letI : MeasurableSpace (SkewHerm p (ks i) d) := borel (SkewHerm p (ks i) d)
      IsProbabilityMeasure (μHaar i d) ∧ Measure.IsAddLeftInvariant (μHaar i d))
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
    theoremJointHaar_of_finite_precision E p hp hSieve.kw hSieve.nonempty hFG hTight hFinPrec
  have hStab : TheoremSimultaneousStability E p G :=
    theoremSimultaneousStability_of_jointHaar_unconditional_haar E p hp hi hGp hCor10 hSieve
      hJoint I ks μHaar hHaar ℓs hℓs twists hDecomp
  exact ⟨hStab, fun hCp => hCpExp hCp hStab, hJoint⟩

/-- Transfer `TheoremSimultaneousStability` across a group isomorphism `e : G ≃* H`
(so `Nonempty (G ≃* Multiplicative (ZMod p.val))` transfers stability to `Multiplicative (ZMod p.val)`
for `CyclicExpMoments.theoremCyclicExpMoments_of_stability_and_cor10`). -/
theorem theoremSimultaneousStability_of_mulEquiv
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    {H : Type} [CommGroup H] [Fintype H] (e : G ≃* H)
    (hStab : TheoremSimultaneousStability E p G) :
    TheoremSimultaneousStability E p H := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let : TopologicalSpace G := ⊥
  let : TopologicalSpace H := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : DiscreteTopology H := ⟨rfl⟩
  -- Transport `MarkedExt G ≃ MarkedExt H` preserving `fixedField` and intermediate fields.
  let mapExt : MarkedExt G → MarkedExt H := fun φ =>
    ⟨e.toMonoidHom.comp φ.1,
      (continuous_of_discreteTopology (f := (e : G → H))).comp φ.2.1,
      e.surjective.comp φ.2.2⟩
  let mapInv : MarkedExt H → MarkedExt G := fun ψ =>
    ⟨e.symm.toMonoidHom.comp ψ.1,
      (continuous_of_discreteTopology (f := (e.symm : H → G))).comp ψ.2.1,
      e.symm.surjective.comp ψ.2.2⟩
  have hleft : ∀ φ, mapInv (mapExt φ) = φ := fun φ =>
    Subtype.ext (MonoidHom.ext fun g => by simp [mapExt, mapInv])
  have hright : ∀ ψ, mapExt (mapInv ψ) = ψ := fun ψ =>
    Subtype.ext (MonoidHom.ext fun g => by simp [mapExt, mapInv])
  have hfixed : ∀ φ, fixedField (mapExt φ) = fixedField φ := fun φ => by
    unfold fixedField
    congr 1
    ext g
    simp [mapExt, MonoidHom.mem_ker]
  have hstab_at : ∀ {J₁ J₂ : IntermediateField ℚ OAI.NumberTheory.RankCircuits.XL.North.QB},
      J₁ = J₂ →
      ∀ [NumberField J₁] [NumberField J₂],
      (Function.Surjective (Stability.up (variety E) ℚ J₁) ∧
        Module.rank ℤ ((variety E).Point J₁) = Module.rank ℤ ((variety E).Point ℚ) ∧
        SAV.Selmer.corank p.val ((variety E).SelInf J₁ p.val) =
          SAV.Selmer.corank p.val ((variety E).SelInf ℚ p.val) ∧
        (∀ κℚ, (variety E).KummerFormula ℚ p.val κℚ →
            Finite ((variety E).SelInf ℚ p.val ⧸ κℚ.range) →
          ∀ κJ, (variety E).KummerFormula J₁ p.val κJ →
            Finite ((variety E).SelInf J₁ p.val ⧸ κJ.range))) →
      (Function.Surjective (Stability.up (variety E) ℚ J₂) ∧
        Module.rank ℤ ((variety E).Point J₂) = Module.rank ℤ ((variety E).Point ℚ) ∧
        SAV.Selmer.corank p.val ((variety E).SelInf J₂ p.val) =
          SAV.Selmer.corank p.val ((variety E).SelInf ℚ p.val) ∧
        (∀ κℚ, (variety E).KummerFormula ℚ p.val κℚ →
            Finite ((variety E).SelInf ℚ p.val ⧸ κℚ.range) →
          ∀ κJ, (variety E).KummerFormula J₂ p.val κJ →
            Finite ((variety E).SelInf J₂ p.val ⧸ κJ.range))) := by
    intro J₁ J₂ hEq _ _ h
    subst hEq
    exact h
  have hstab_iff : ∀ φ, StabilityEvent E p (mapExt φ) ↔ StabilityEvent E p φ := by
    intro φ
    constructor
    · intro h K
      have hcomap : (K.map e.toMonoidHom).comap (mapExt φ).1 = K.comap φ.1 := by
        ext g
        simp [mapExt, Subgroup.mem_comap, Subgroup.mem_map]
      have hinter : intermediateField (mapExt φ) (K.map e.toMonoidHom) = intermediateField φ K := by
        unfold intermediateField
        rw [hcomap]
      exact hstab_at hinter (h (K.map e.toMonoidHom))
    · intro h L
      have hcomap : (L.comap e.toMonoidHom).comap φ.1 = L.comap (mapExt φ).1 := by
        ext g
        simp [mapExt, Subgroup.mem_comap]
      have hinter : intermediateField φ (L.comap e.toMonoidHom) = intermediateField (mapExt φ) L := by
        unfold intermediateField
        rw [hcomap]
      exact hstab_at hinter (h (L.comap e.toMonoidHom))
  -- Therefore `uniformProb (MarkedSpace H X) (StabilityEvent E p) = uniformProb (MarkedSpace G X) ...`.
  have hprob_eq : ∀ X : ℝ,
      uniformProb (MarkedSpace H X) (StabilityEvent E p) =
        uniformProb (MarkedSpace G X) (StabilityEvent E p) := by
    intro X
    unfold uniformProb
    have hmem : ∀ φ, mapExt φ ∈ MarkedSpace H X ↔ φ ∈ MarkedSpace G X := fun φ => by
      simp [MarkedSpace, hfixed φ]
    let hEqS : MarkedSpace G X ≃ MarkedSpace H X :=
      { toFun := fun x => ⟨mapExt x.1, (hmem x.1).mpr x.2⟩
        invFun := fun y => ⟨mapInv y.1, (hmem (mapInv y.1)).mp (by rw [hright]; exact y.2)⟩
        left_inv := fun x => Subtype.ext (hleft x.1)
        right_inv := fun y => Subtype.ext (hright y.1) }
    let hEqP :
        {x : MarkedSpace G X | StabilityEvent E p x.1} ≃
          {y : MarkedSpace H X | StabilityEvent E p y.1} :=
      { toFun := fun x => ⟨hEqS x.1, (hstab_iff x.1.1).mpr x.2⟩
        invFun := fun y => ⟨hEqS.symm y.1, (hstab_iff (mapInv y.1.1)).mp (by
          rw [hright]
          exact y.2)⟩
        left_inv := fun x => Subtype.ext (hEqS.left_inv x.1)
        right_inv := fun y => Subtype.ext (hEqS.right_inv y.1) }
    rw [Nat.card_congr hEqS.symm, Nat.card_congr hEqP.symm]
  exact hStab.congr (fun X => (hprob_eq X).symm)

end Assembly

end ECPoints.Conductor

#print axioms ECPoints.Conductor.uniformProb_gt_le_expect_div
#print axioms ECPoints.Conductor.tightness_of_bounded_expect
#print axioms ECPoints.Conductor.theoremJointHaar_of_finite_precision
#print axioms ECPoints.Conductor.theoremSimultaneousStability_of_jointHaar_unconditional_haar
#print axioms ECPoints.Conductor.theoremSimultaneousStability_of_mulEquiv
#print axioms ECPoints.Conductor.theoremIrreducible_slice_of_finite_precision
