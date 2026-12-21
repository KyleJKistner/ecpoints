import Bridge.ConductorStability
import Mathlib.RingTheory.Nakayama

/-!
# Finite-precision TV reduction to `Statement.TheoremJointHaar` and Haar → Stability bridge

Implements the exact probability and module-theoretic conclusion of `abelian.tex`
(`#L654-L693`) with zero `sorry` and standard axioms only:
- `pi_mem_jacobson_bot`: `π ∈ Ideal.jacobson ⊥` in `CycloRing p k` via `Complete C.π`.
- `killedByPiPow_of_mod_succ` (Nakayama's lemma): for any finitely generated
  `CycloRing p k`-module `M`, `KilledByPiPow p k m (modPiPow p k (m + 1) M) → KilledByPiPow p k m M`.
- `exists_killedByPiPow_skewCoker_of_det_ne_zero`: `det U ≠ 0 → ∃ m, KilledByPiPow p k m (skewCoker U)`.
- `theoremJointHaar_of_tight_and_finite_precision`: reduces the full locked
  `ECPoints.Statement.TheoremJointHaar E p G` to tightness of `d_χ`, Haar torsion-tail
  vanishing, and finite-precision joint TV convergence at every fixed `(d, m)`.
- `topRankStability_of_jointHaar` & `theoremSimultaneousStability_of_jointHaar`: derives
  top-field rank stability and full `ECPoints.Statement.TheoremSimultaneousStability E p G`
  from `TheoremJointHaar` + rational character-orbit rank decomposition + `ConductorSieveHyp`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

namespace ECPoints.Conductor

open Filter Topology MeasureTheory SAV
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Coef ECPoints.Frequency
open ECPoints.Curve ECPoints.Stability
open scoped Classical BigOperators

/-! ## 1. Precision-`m` truncation, Nakayama's lemma, and determinant torsion -/

section Precision

variable (p : Nat.Primes) (k : ℕ)

/-- The `m`-th power of the uniformizer `π = (standard p.val k).C.π` in `CycloRing p k`. -/
def piPow (m : ℕ) : CycloRing p k :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (standard p.val k).C.π ^ m

/-- The precision-`m` truncation `M / π^m M` of a `CycloRing p k`-module `M`. -/
abbrev modPiPow (m : ℕ) (M : Type) [AddCommGroup M] [Module (CycloRing p k) M] : Type :=
  M ⧸ (Ideal.span ({piPow p k m} : Set (CycloRing p k)) • (⊤ : Submodule (CycloRing p k) M))

/-- An `𝒪`-module `M` is killed by `π^m`. -/
def KilledByPiPow (m : ℕ) (M : Type) [AddCommGroup M] [Module (CycloRing p k) M] : Prop :=
  ∀ x : M, piPow p k m • x = 0

lemma killedByPiPow_of_le {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    {M : Type} [AddCommGroup M] [Module (CycloRing p k) M]
    (h : KilledByPiPow p k m₁ M) : KilledByPiPow p k m₂ M := by
  intro x
  have : Fact p.val.Prime := ⟨p.property⟩
  have hpow : piPow p k m₂ = piPow p k (m₂ - m₁) * piPow p k m₁ := by
    unfold piPow
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, mul_smul, h x, smul_zero]

lemma killedByPiPow_iff_mod_eq_bot (m : ℕ)
    (M : Type) [AddCommGroup M] [Module (CycloRing p k) M] :
    KilledByPiPow p k m M ↔
      Ideal.span ({piPow p k m} : Set (CycloRing p k)) • (⊤ : Submodule (CycloRing p k) M) = ⊥ := by
  rw [eq_bot_iff, Submodule.smul_le]
  constructor
  · intro h r hr x _
    rw [Ideal.mem_span_singleton] at hr
    obtain ⟨a, rfl⟩ := hr
    rw [mul_comm, mul_smul, h x, smul_zero]
    exact Submodule.zero_mem _
  · intro h x
    exact (Submodule.mem_bot (CycloRing p k)).mp
      (h (piPow p k m) (Ideal.subset_span rfl) x Submodule.mem_top)

/-- If `M` is killed by `π^m`, then `M ≃ₗ[𝒪] M / π^m M`. -/
def equivModPiPowOfKilled {m : ℕ} {M : Type} [AddCommGroup M] [Module (CycloRing p k) M]
    (h : KilledByPiPow p k m M) : M ≃ₗ[CycloRing p k] modPiPow p k m M :=
  (Submodule.quotEquivOfEqBot _ ((killedByPiPow_iff_mod_eq_bot p k m M).mp h)).symm

/-- `KilledByPiPow` is an isomorphism invariant of `CycloRing p k`-modules. -/
theorem killedByPiPow_of_sameIsoClass {m : ℕ}
    {M N : Type} [AddCommGroup M] [Module (CycloRing p k) M]
    [AddCommGroup N] [Module (CycloRing p k) N]
    (h : SameIsoClass (R := CycloRing p k) M N) :
    KilledByPiPow p k m M ↔ KilledByPiPow p k m N := by
  obtain ⟨e⟩ := h
  constructor
  · intro hM y
    have := congrArg e (hM (e.symm y))
    simpa [map_smul, map_zero] using this
  · intro hN x
    have := congrArg e.symm (hN (e x))
    simpa [map_smul, map_zero] using this

/-- The uniformizer `π` lies in the Jacobson radical of `CycloRing p k` (by geometric series
via completeness `(standard p.val k).complete`). -/
theorem pi_mem_jacobson_bot :
    letI : Fact p.val.Prime := ⟨p.property⟩
    (standard p.val k).C.π ∈ Ideal.jacobson (⊥ : Ideal (CycloRing p k)) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  let M := standard p.val k
  let π : CycloRing p k := M.C.π
  rw [Ideal.mem_jacobson_bot]
  intro a
  -- Construct inverse of `a * π + 1` as the limit of partial sums `∑_{j < n} (-a * π)^j`.
  let s : ℕ → CycloRing p k := fun n => ∑ j ∈ Finset.range n, (-a * π) ^ j
  have hstep : ∀ n : ℕ, π ^ n ∣ s (n + 1) - s n := by
    intro n
    have hdiff : s (n + 1) - s n = (-a) ^ n * π ^ n := by
      simp only [s, Finset.sum_range_succ, add_sub_cancel_left, mul_pow]
    rw [hdiff]
    exact dvd_mul_left _ _
  obtain ⟨y, hy⟩ := M.complete s hstep
  have hprod_eq : (a * π + 1) * y = 1 := by
    apply sub_eq_zero.mp
    apply M.C.uniformizer.separated M.C.ρ ((M.C.kernel _).mpr (dvd_refl _))
    intro n
    have hgeom : (a * π + 1) * s n - 1 = -((-a * π) ^ n) := by
      induction n with
      | zero => simp [s]
      | succ n ih =>
        simp only [s, Finset.sum_range_succ, mul_add]
        have h1 : (a * π + 1) * ∑ j ∈ Finset.range n, (-a * π) ^ j =
            1 - (-a * π) ^ n := by
          have := ih
          linear_combination this
        rw [h1]
        ring
    have hd1 : π ^ n ∣ (a * π + 1) * (y - s n) := dvd_mul_of_dvd_right (hy n) _
    have hd2 : π ^ n ∣ (a * π + 1) * s n - 1 := by
      rw [hgeom, mul_pow]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    have hsum : (a * π + 1) * y - 1 = (a * π + 1) * (y - s n) + ((a * π + 1) * s n - 1) := by
      ring
    rw [hsum]
    exact dvd_add hd1 hd2
  exact isUnit_iff_exists_inv.mpr ⟨y, by rw [mul_comm π a]; exact hprod_eq⟩

/-- Nakayama's lemma at precision `m + 1`: for any finitely generated `CycloRing p k`-module `M`,
`M` is killed by `π^m` if and only if its truncation `M / π^(m+1) M` is killed by `π^m`. -/
theorem killedByPiPow_iff_mod_succ {m : ℕ}
    (M : Type) [AddCommGroup M] [Module (CycloRing p k) M] [Module.Finite (CycloRing p k) M] :
    KilledByPiPow p k m M ↔ KilledByPiPow p k m (modPiPow p k (m + 1) M) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  constructor
  · intro hM q
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      change Submodule.Quotient.mk (piPow p k m • x) = 0
      rw [hM x]
      rfl
  · intro hmod
    let N : Submodule (CycloRing p k) M :=
      Ideal.span ({piPow p k m} : Set (CycloRing p k)) • (⊤ : Submodule (CycloRing p k) M)
    let Iπ : Ideal (CycloRing p k) := Ideal.span {(standard p.val k).C.π}
    have hNfg : N.FG :=
      (Module.Finite.fg_top (R := CycloRing p k) (M := M)).smul
        (Submodule.fg_span_singleton (piPow p k m))
    have hIjac : Iπ ≤ Ideal.jacobson ⊥ := by
      rw [Ideal.span_singleton_le_iff_mem]
      exact pi_mem_jacobson_bot p k
    have hle : N ≤ Iπ • N := by
      rw [show N = Ideal.span ({piPow p k m} : Set (CycloRing p k)) • ⊤ from rfl, Submodule.smul_le]
      intro r hr x _
      rw [Ideal.mem_span_singleton] at hr
      obtain ⟨a, rfl⟩ := hr
      have hq0 : piPow p k m • (Submodule.Quotient.mk x : modPiPow p k (m + 1) M) = 0 := hmod _
      change Submodule.Quotient.mk (piPow p k m • x) = 0 at hq0
      rw [Submodule.Quotient.mk_eq_zero] at hq0
      have hspan_eq :
          Ideal.span ({piPow p k (m + 1)} : Set (CycloRing p k)) =
            Iπ * Ideal.span ({piPow p k m} : Set (CycloRing p k)) := by
        rw [Ideal.span_singleton_mul_span_singleton]
        congr 1
        unfold piPow
        rw [pow_succ']
      have hmem : piPow p k m • x ∈ Iπ • N := by
        rw [← Submodule.mul_smul, ← hspan_eq]
        exact hq0
      rw [mul_comm, mul_smul]
      exact (Iπ • N).smul_mem a hmem
    have hbot : N = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot Iπ N hNfg hle hIjac
    exact (killedByPiPow_iff_mod_eq_bot p k m M).mpr hbot

/-- When `M` is finitely generated over `𝒪` and `B` is isomorphism-invariant,
`KilledByPiPow m M ∧ B M ↔ KilledByPiPow m (modPiPow (m+1) M) ∧ B (modPiPow (m+1) M)`. -/
theorem trunc_event_iff {m : ℕ}
    (B : (M : Type) → [AddCommGroup M] → [Module (CycloRing p k) M] → Prop)
    (hIso : ∀ (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
      (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
      SameIsoClass (R := CycloRing p k) M N → (B M ↔ B N))
    (M : Type) [AddCommGroup M] [Module (CycloRing p k) M] [Module.Finite (CycloRing p k) M] :
    (KilledByPiPow p k m M ∧ B M) ↔
      (KilledByPiPow p k m (modPiPow p k (m + 1) M) ∧ B (modPiPow p k (m + 1) M)) := by
  rw [← killedByPiPow_iff_mod_succ p k M]
  refine and_congr_right fun hkill => ?_
  have hkill1 : KilledByPiPow p k (m + 1) M := killedByPiPow_of_le p k (Nat.le_succ m) hkill
  exact hIso M (modPiPow p k (m + 1) M) ⟨equivModPiPowOfKilled p k hkill1⟩

/-- If `U : SkewHerm p k d` has `U.1.det ≠ 0`, then `skewCoker U` is killed by `π^m` for some `m`. -/
theorem exists_killedByPiPow_skewCoker_of_det_ne_zero {d : ℕ}
    (U : SkewHerm p k d) (hdet : U.1.det ≠ 0) :
    ∃ m : ℕ, KilledByPiPow p k m (skewCoker U) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨m, u, hfac⟩ := (standard p.val k).C.uniformizer.factor U.1.det hdet
  refine ⟨m, fun q => ?_⟩
  induction q using Submodule.Quotient.induction_on with
  | _ v =>
    change Submodule.Quotient.mk (piPow p k m • v) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    let w : Fin d → CycloRing p k := (↑u⁻¹ : CycloRing p k) • (U.1.adjugate.mulVec v)
    refine ⟨w, ?_⟩
    change U.1.mulVec w = piPow p k m • v
    calc
      U.1.mulVec w
        = (↑u⁻¹ : CycloRing p k) • U.1.mulVec (U.1.adjugate.mulVec v) := by
            simp [w, Matrix.mulVec_smul]
      _ = (↑u⁻¹ : CycloRing p k) • ((U.1 * U.1.adjugate).mulVec v) := by
            rw [Matrix.mulVec_mulVec]
      _ = (↑u⁻¹ : CycloRing p k) • (U.1.det • v) := by
            rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = ((↑u⁻¹ : CycloRing p k) * U.1.det) • v := by rw [smul_smul]
      _ = piPow p k m • v := by
            congr 1
            rw [hfac]
            have hmul : (↑u⁻¹ : CycloRing p k) * (u : CycloRing p k) = 1 := Units.inv_mul u
            calc
              (↑u⁻¹ : CycloRing p k) * ((standard p.val k).C.π ^ m * (u : CycloRing p k))
                = ((↑u⁻¹ : CycloRing p k) * (u : CycloRing p k)) * (standard p.val k).C.π ^ m := by ring
              _ = (standard p.val k).C.π ^ m := by rw [hmul, one_mul]
              _ = piPow p k m := rfl

end Precision

/-! ## 2. Reduction of `Statement.TheoremJointHaar` to tightness + finite precision -/

section JointHaarReduction

variable {G : Type} [CommGroup G] [Fintype G]

/-- Finite-precision reduction (`abelian.tex` #L654-L663):
proves the full locked `ECPoints.Statement.TheoremJointHaar E p G` from:
1. finite generation of `𝕏_χ` over `𝒪 = CycloRing p k`,
2. tightness of `d_χ`,
3. vanishing Haar tail of the torsion exponent (`∀ d ε, ∃ m, μHaar d {¬ KilledByPiPow m} < ε`),
4. finite-precision joint TV convergence at every fixed `(d, m)`. -/
theorem theoremJointHaar_of_tight_and_finite_precision
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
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
    (hHaarTail : ∀ (k : ℕ),
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI (d : ℕ) : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      ∀ (μHaar : ∀ d : ℕ, Measure (SkewHerm p k d))
        (_hHaar : ∀ d, IsProbabilityMeasure (μHaar d) ∧ Measure.IsAddLeftInvariant (μHaar d))
        (d : ℕ) (ε : ℝ), 0 < ε → ∃ m : ℕ,
        (μHaar d {U : SkewHerm p k d | ¬ KilledByPiPow p k m (skewCoker U)}).toReal < ε)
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
  have : Fact p.val.Prime := ⟨p.property⟩
  intro k μHaar hHaar ℓ hℓ twist ε hε
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let (d : ℕ) : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  let dimOf (φ : MarkedExt G) : ℕ :=
    let tw := twist φ
    letI := tw.dualMod
    residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)
  -- Step 1: Dimension cutoff `D` with `P(d_χ > D) < ε / 6`.
  obtain ⟨D, hD⟩ := hTight k ℓ hℓ twist (ε / 6) (by linarith)
  -- Step 2: Uniform precision `m` with Haar tail `< ε / 6` for all `d ≤ D`.
  have hm_exists : ∃ m : ℕ, ∀ d ≤ D,
      (μHaar d {U : SkewHerm p k d | ¬ KilledByPiPow p k m (skewCoker U)}).toReal < ε / 6 := by
    have hchoice : ∀ d : Fin (D + 1), ∃ m : ℕ,
        (μHaar d.1 {U : SkewHerm p k d.1 | ¬ KilledByPiPow p k m (skewCoker U)}).toReal < ε / 6 :=
      fun d => hHaarTail k μHaar hHaar d.1 (ε / 6) (by linarith)
    choose ms hms using hchoice
    refine ⟨Finset.univ.sup ms, fun d hd => ?_⟩
    have hle : ms ⟨d, Nat.lt_succ_of_le hd⟩ ≤ Finset.univ.sup ms :=
      Finset.le_sup (Finset.mem_univ _)
    have hsub : {U : SkewHerm p k d | ¬ KilledByPiPow p k (Finset.univ.sup ms) (skewCoker U)} ⊆
        {U : SkewHerm p k d | ¬ KilledByPiPow p k (ms ⟨d, Nat.lt_succ_of_le hd⟩) (skewCoker U)} :=
      fun U hU hkill => hU (killedByPiPow_of_le p k hle hkill)
    have : IsProbabilityMeasure (μHaar d) := (hHaar d).1
    have hmono :
        (μHaar d {U : SkewHerm p k d | ¬ KilledByPiPow p k (Finset.univ.sup ms) (skewCoker U)}).toReal ≤
        (μHaar d {U : SkewHerm p k d | ¬ KilledByPiPow p k (ms ⟨d, Nat.lt_succ_of_le hd⟩) (skewCoker U)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    exact lt_of_le_of_lt hmono (hms ⟨d, Nat.lt_succ_of_le hd⟩)
  obtain ⟨m, hm⟩ := hm_exists
  -- Step 3: Finite-precision TV accuracy at precision `m + 1` for every `d ≤ D`.
  have hδpos : 0 < ε / (6 * (D + 1 : ℝ)) := by positivity
  have hFP_all : ∀ᶠ X : ℝ in atTop, ∀ d ∈ Finset.range (D + 1),
      ∀ (B₀ : LocalProfile E p k →
          (M : Type) → [AddCommGroup M] → [Module (CycloRing p k) M] → Prop)
        (_hIso₀ : ∀ prof (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
          (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
          SameIsoClass (R := CycloRing p k) M N → (B₀ prof M ↔ B₀ prof N)),
        let act_d :=
          uniformProb (MarkedSpace G X) (fun φ =>
            let tw := twist φ
            letI := tw.dualMod
            dimOf φ = d ∧
            B₀ (profileOf E p k (ℓ.comp φ.1))
              (modPiPow p k (m + 1) (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)))
        let mod_d :=
          uniformExpect (MarkedSpace G X) (fun φ =>
            if dimOf φ = d then
              (μHaar d {U : SkewHerm p k d |
                B₀ (profileOf E p k (ℓ.comp φ.1)) (modPiPow p k (m + 1) (skewCoker U))}).toReal
            else 0)
        |act_d - mod_d| < ε / (6 * (D + 1 : ℝ)) := by
    rw [eventually_all_finset]
    intro d _
    exact hFinPrec k μHaar hHaar ℓ hℓ twist d (m + 1) _ hδpos
  -- Step 4: Assemble all error bounds for large `X`.
  filter_upwards [hNE, hD, hFP_all] with X hXne hDX hFPX
  intro B hIso
  let W := (markedSpace_finite hKW X).toFinset
  let w : ℝ := (1 : ℝ) / (W.card : ℝ)
  have hcard_pos : (0 : ℝ) < W.card := by
    obtain ⟨φ, hφ⟩ := hXne
    exact_mod_cast Finset.card_pos.mpr ⟨φ, (markedSpace_finite hKW X).mem_toFinset.mpr hφ⟩
  have hw_nn : 0 ≤ w := by positivity
  have hsum_w : ∑ _φ ∈ W, w = 1 := by
    simp [w, Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
  have hprob_eq : ∀ P : MarkedExt G → Prop,
      uniformProb (MarkedSpace G X) P = ∑ φ ∈ W, if P φ then w else 0 := fun P =>
    uniformProb_eq_mass (markedSpace_finite hKW X) P
  have hexp_eq : ∀ f : MarkedExt G → ℝ,
      uniformExpect (MarkedSpace G X) f = ∑ φ ∈ W, f φ * w := by
    intro f
    unfold uniformExpect
    have hcardS : Nat.card (MarkedSpace G X) = W.card := by
      let : Fintype (MarkedSpace G X) := (markedSpace_finite hKW X).fintype
      rw [Nat.card_eq_fintype_card, Set.Finite.card_toFinset]
    have htsum : ∑' x : MarkedSpace G X, f x.1 = ∑ φ ∈ W, f φ := by
      let : Fintype (MarkedSpace G X) := (markedSpace_finite hKW X).fintype
      rw [tsum_fintype]
      refine Finset.sum_bij (fun (x : MarkedSpace G X) _ => x.1) ?_ ?_ ?_ ?_
      · intro x _; exact (markedSpace_finite hKW X).mem_toFinset.mpr x.2
      · intro x _ y _ h; exact Subtype.ext h
      · intro φ hφ; exact ⟨⟨φ, (markedSpace_finite hKW X).mem_toFinset.mp hφ⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hcardS, htsum, ← Finset.sum_mul, div_eq_mul_inv]
    simp [w]
  -- Define finite-precision test events `B_trunc` and `B_long`.
  let B_trunc : LocalProfile E p k →
      (M : Type) → [AddCommGroup M] → [Module (CycloRing p k) M] → Prop :=
    fun prof M _ _ => KilledByPiPow p k m M ∧ B prof M
  have hIso_trunc : ∀ prof (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
      (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
      SameIsoClass (R := CycloRing p k) M N → (B_trunc prof M ↔ B_trunc prof N) :=
    fun prof M _ _ N _ _ hMN =>
      and_congr (killedByPiPow_of_sameIsoClass p k hMN) (hIso prof M N hMN)
  let B_long : LocalProfile E p k →
      (M : Type) → [AddCommGroup M] → [Module (CycloRing p k) M] → Prop :=
    fun _ M _ _ => ¬ KilledByPiPow p k m M
  have hIso_long : ∀ prof (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
      (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
      SameIsoClass (R := CycloRing p k) M N → (B_long prof M ↔ B_long prof N) :=
    fun _ M _ _ N _ _ hMN => not_congr (killedByPiPow_of_sameIsoClass p k hMN)
  -- Shorthands for the actual and model expressions.
  let P_act (φ : MarkedExt G) : Prop :=
    let tw := twist φ
    letI := tw.dualMod
    B (profileOf E p k (ℓ.comp φ.1)) (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)
  let P_kill (φ : MarkedExt G) : Prop :=
    let tw := twist φ
    letI := tw.dualMod
    KilledByPiPow p k m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)
  let f_mod (φ : MarkedExt G) : ℝ :=
    (μHaar (dimOf φ) {U : SkewHerm p k (dimOf φ) |
      B (profileOf E p k (ℓ.comp φ.1)) (skewCoker U)}).toReal
  let f_mod_trunc (φ : MarkedExt G) : ℝ :=
    (μHaar (dimOf φ) {U : SkewHerm p k (dimOf φ) |
      KilledByPiPow p k m (skewCoker U) ∧
      B (profileOf E p k (ℓ.comp φ.1)) (skewCoker U)}).toReal
  let f_mod_long (φ : MarkedExt G) : ℝ :=
    (μHaar (dimOf φ) {U : SkewHerm p k (dimOf φ) |
      ¬ KilledByPiPow p k m (skewCoker U)}).toReal
  -- Key Nakayama identifications on both actual `𝕏_χ` and `skewCoker U`.
  have hact_trunc_iff : ∀ φ : MarkedExt G,
      (P_kill φ ∧ P_act φ) ↔
        (let tw := twist φ
         letI := tw.dualMod
         B_trunc (profileOf E p k (ℓ.comp φ.1))
           (modPiPow p k (m + 1) (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))) := by
    intro φ
    let tw := twist φ
    let := tw.dualMod
    have : Module.Finite (CycloRing p k)
        (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) := hFG k ℓ twist φ
    exact trunc_event_iff p k (B (profileOf E p k (ℓ.comp φ.1)))
      (hIso (profileOf E p k (ℓ.comp φ.1))) _
  have hact_long_iff : ∀ φ : MarkedExt G,
      (¬ P_kill φ) ↔
        (let tw := twist φ
         letI := tw.dualMod
         B_long (profileOf E p k (ℓ.comp φ.1))
           (modPiPow p k (m + 1) (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))) := by
    intro φ
    let tw := twist φ
    let := tw.dualMod
    have : Module.Finite (CycloRing p k)
        (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) := hFG k ℓ twist φ
    exact not_congr (killedByPiPow_iff_mod_succ p k _)
  have hcoker_trunc_eq : ∀ (d : ℕ) (prof : LocalProfile E p k),
      {U : SkewHerm p k d | KilledByPiPow p k m (skewCoker U) ∧ B prof (skewCoker U)} =
      {U : SkewHerm p k d | B_trunc prof (modPiPow p k (m + 1) (skewCoker U))} := by
    intro d prof
    ext U
    exact trunc_event_iff p k (B prof) (hIso prof) (skewCoker U)
  have hcoker_long_eq : ∀ (d : ℕ) (prof : LocalProfile E p k),
      {U : SkewHerm p k d | ¬ KilledByPiPow p k m (skewCoker U)} =
      {U : SkewHerm p k d | B_long prof (modPiPow p k (m + 1) (skewCoker U))} := by
    intro d prof
    ext U
    exact not_congr (killedByPiPow_iff_mod_succ p k (skewCoker U))
  -- Compare `actual` to `act_trunc` (`dim ≤ D ∧ P_kill ∧ P_act`):
  let act_trunc := uniformProb (MarkedSpace G X) (fun φ => dimOf φ ≤ D ∧ P_kill φ ∧ P_act φ)
  let mod_trunc := uniformExpect (MarkedSpace G X) (fun φ =>
    if dimOf φ ≤ D then f_mod_trunc φ else 0)
  let act_long := uniformProb (MarkedSpace G X) (fun φ => dimOf φ ≤ D ∧ ¬ P_kill φ)
  let mod_long := uniformExpect (MarkedSpace G X) (fun φ =>
    if dimOf φ ≤ D then f_mod_long φ else 0)
  -- (A) `|act_trunc - mod_trunc| < ε / 6` by summing `hFPX` over `d ∈ range (D + 1)`.
  have hErr_trunc : |act_trunc - mod_trunc| < ε / 6 := by
    have hsum_act : act_trunc =
        ∑ d ∈ Finset.range (D + 1),
          uniformProb (MarkedSpace G X) (fun φ =>
            let tw := twist φ
            letI := tw.dualMod
            dimOf φ = d ∧
            B_trunc (profileOf E p k (ℓ.comp φ.1))
              (modPiPow p k (m + 1) (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))) := by
      simp only [act_trunc, hprob_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases hle : dimOf φ ≤ D
      · have hmem : dimOf φ ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        rw [Finset.sum_eq_single (dimOf φ)]
        · simp [hle, hact_trunc_iff φ]
        · intro d _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · simp [hle]
        · intro d hd
          have hne : dimOf φ ≠ d := by have := Finset.mem_range.mp hd; omega
          simp [hne]
    have hsum_mod : mod_trunc =
        ∑ d ∈ Finset.range (D + 1),
          uniformExpect (MarkedSpace G X) (fun φ =>
            if dimOf φ = d then
              (μHaar d {U : SkewHerm p k d |
                B_trunc (profileOf E p k (ℓ.comp φ.1)) (modPiPow p k (m + 1) (skewCoker U))}).toReal
            else 0) := by
      simp only [mod_trunc, hexp_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases hle : dimOf φ ≤ D
      · have hmem : dimOf φ ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        rw [Finset.sum_eq_single (dimOf φ)]
        · simp only [hle, ↓reduceIte, f_mod_trunc, hcoker_trunc_eq]
        · intro d _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · simp [hle]
        · intro d hd
          have hne : dimOf φ ≠ d := by have := Finset.mem_range.mp hd; omega
          simp [hne]
    rw [hsum_act, hsum_mod, ← Finset.sum_sub_distrib]
    calc
      |∑ d ∈ Finset.range (D + 1), _|
        ≤ ∑ d ∈ Finset.range (D + 1), |_| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _d ∈ Finset.range (D + 1), (ε / (6 * (D + 1 : ℝ))) := by
          apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero D))
          intro d hd
          exact hFPX d hd B_trunc hIso_trunc
      _ = ε / 6 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          have hD1 : (D : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  -- (B) `|act_long - mod_long| < ε / 6` by the exact same sum over `d ∈ range (D + 1)`.
  have hErr_long : |act_long - mod_long| < ε / 6 := by
    have hsum_act : act_long =
        ∑ d ∈ Finset.range (D + 1),
          uniformProb (MarkedSpace G X) (fun φ =>
            let tw := twist φ
            letI := tw.dualMod
            dimOf φ = d ∧
            B_long (profileOf E p k (ℓ.comp φ.1))
              (modPiPow p k (m + 1) (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))) := by
      simp only [act_long, hprob_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases hle : dimOf φ ≤ D
      · have hmem : dimOf φ ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        rw [Finset.sum_eq_single (dimOf φ)]
        · simp [hle, hact_long_iff φ]
        · intro d _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · simp [hle]
        · intro d hd
          have hne : dimOf φ ≠ d := by have := Finset.mem_range.mp hd; omega
          simp [hne]
    have hsum_mod : mod_long =
        ∑ d ∈ Finset.range (D + 1),
          uniformExpect (MarkedSpace G X) (fun φ =>
            if dimOf φ = d then
              (μHaar d {U : SkewHerm p k d |
                B_long (profileOf E p k (ℓ.comp φ.1)) (modPiPow p k (m + 1) (skewCoker U))}).toReal
            else 0) := by
      simp only [mod_long, hexp_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases hle : dimOf φ ≤ D
      · have hmem : dimOf φ ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        rw [Finset.sum_eq_single (dimOf φ)]
        · simp only [hle, ↓reduceIte, f_mod_long]
          rw [hcoker_long_eq (dimOf φ) (profileOf E p k (ℓ.comp φ.1))]
        · intro d _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · simp [hle]
        · intro d hd
          have hne : dimOf φ ≠ d := by have := Finset.mem_range.mp hd; omega
          simp [hne]
    rw [hsum_act, hsum_mod, ← Finset.sum_sub_distrib]
    calc
      |∑ d ∈ Finset.range (D + 1), _|
        ≤ ∑ d ∈ Finset.range (D + 1), |_| := Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _d ∈ Finset.range (D + 1), (ε / (6 * (D + 1 : ℝ))) := by
          apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero D))
          intro d hd
          exact hFPX d hd B_long hIso_long
      _ = ε / 6 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          have hD1 : (D : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  -- (C) `mod_long ≤ ε / 6` from `hm`.
  have hMod_long_le : mod_long ≤ ε / 6 := by
    dsimp only [mod_long]
    rw [hexp_eq]
    calc
      ∑ φ ∈ W, (if dimOf φ ≤ D then f_mod_long φ else 0) * w
        ≤ ∑ φ ∈ W, (ε / 6) * w := by
          apply Finset.sum_le_sum
          intro φ _
          apply mul_le_mul_of_nonneg_right _ hw_nn
          split_ifs with hle
          · exact (hm (dimOf φ) hle).le
          · linarith
      _ = (ε / 6) * ∑ _φ ∈ W, w := by rw [← Finset.mul_sum]
      _ = ε / 6 := by rw [hsum_w, mul_one]
  -- (D) `|actual - act_trunc| ≤ P(dimOf > D) + act_long`.
  have hAct_diff :
      |uniformProb (MarkedSpace G X) P_act - act_trunc| ≤
        uniformProb (MarkedSpace G X) (fun φ => D < dimOf φ) + act_long := by
    have hge : act_trunc ≤ uniformProb (MarkedSpace G X) P_act :=
      uniformProb_mono (markedSpace_finite hKW X) fun φ _ h => h.2.2
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    simp only [act_trunc, act_long, hprob_eq]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro φ _
    by_cases hd : dimOf φ ≤ D
    · have hnd : ¬ D < dimOf φ := Nat.not_lt.mpr hd
      by_cases hk : P_kill φ <;> by_cases hp : P_act φ <;> simp [hd, hnd, hk, hp, hw_nn]
    · have hlt : D < dimOf φ := Nat.lt_of_not_ge hd
      by_cases hk : P_kill φ <;> by_cases hp : P_act φ <;> simp [hd, hlt, hk, hp, hw_nn]
  -- (E) `|model - mod_trunc| ≤ P(dimOf > D) + mod_long`.
  have hMod_diff :
      |uniformExpect (MarkedSpace G X) f_mod - mod_trunc| ≤
        uniformProb (MarkedSpace G X) (fun φ => D < dimOf φ) + mod_long := by
    have hf_le : ∀ φ, f_mod_trunc φ ≤ f_mod φ := fun φ => by
      have : IsProbabilityMeasure (μHaar (dimOf φ)) := (hHaar (dimOf φ)).1
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun U hU => hU.2)
    have hf_sub : ∀ φ, f_mod φ - f_mod_trunc φ ≤ f_mod_long φ := fun φ => by
      have : IsProbabilityMeasure (μHaar (dimOf φ)) := (hHaar (dimOf φ)).1
      let μ := μHaar (dimOf φ)
      let S₁ := {U : SkewHerm p k (dimOf φ) |
        KilledByPiPow p k m (skewCoker U) ∧ B (profileOf E p k (ℓ.comp φ.1)) (skewCoker U)}
      let S₂ := {U : SkewHerm p k (dimOf φ) | ¬ KilledByPiPow p k m (skewCoker U)}
      let S := {U : SkewHerm p k (dimOf φ) | B (profileOf E p k (ℓ.comp φ.1)) (skewCoker U)}
      have hcov : S ⊆ S₁ ∪ S₂ := fun U hU => by
        by_cases hk : KilledByPiPow p k m (skewCoker U)
        · exact Or.inl ⟨hk, hU⟩
        · exact Or.inr hk
      have hle : μ S ≤ μ S₁ + μ S₂ := (measure_mono hcov).trans (measure_union_le S₁ S₂)
      have hreal : (μ S).toReal ≤ (μ S₁).toReal + (μ S₂).toReal := by
        have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hle
        rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at this
      linarith
    have hf_le_one : ∀ φ, f_mod φ ≤ 1 := fun φ => by
      have : IsProbabilityMeasure (μHaar (dimOf φ)) := (hHaar (dimOf φ)).1
      have h1 : μHaar (dimOf φ)
          {U : SkewHerm p k (dimOf φ) | B (profileOf E p k (ℓ.comp φ.1)) (skewCoker U)} ≤ 1 := by
        simpa [measure_univ] using measure_mono (μ := μHaar (dimOf φ)) (Set.subset_univ _)
      simpa [f_mod] using ENNReal.toReal_mono ENNReal.one_ne_top h1
    have hge : mod_trunc ≤ uniformExpect (MarkedSpace G X) f_mod := by
      simp only [mod_trunc, hexp_eq]
      apply Finset.sum_le_sum
      intro φ _
      apply mul_le_mul_of_nonneg_right _ hw_nn
      split_ifs
      · exact hf_le φ
      · exact ENNReal.toReal_nonneg
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    simp only [mod_trunc, mod_long, hexp_eq, hprob_eq]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro φ _
    by_cases hd : dimOf φ ≤ D
    · have hnd : ¬ D < dimOf φ := Nat.not_lt.mpr hd
      simp only [hd, hnd, ↓reduceIte, zero_add]
      rw [← sub_mul]
      exact mul_le_mul_of_nonneg_right (hf_sub φ) hw_nn
    · have hlt : D < dimOf φ := Nat.lt_of_not_ge hd
      simp only [hd, hlt, ↓reduceIte, zero_mul, sub_zero, add_zero]
      have := mul_le_mul_of_nonneg_right (hf_le_one φ) hw_nn
      simpa using this
  -- Combine via triangle inequality: `< ε/6 + ε/3 + ε/6 + ε/6 + ε/6 = ε`.
  have hAct_long_lt : act_long < ε / 3 := by
    have := (abs_lt.mp hErr_long).2
    linarith
  have hTri :
      |uniformProb (MarkedSpace G X) P_act - uniformExpect (MarkedSpace G X) f_mod| ≤
        |uniformProb (MarkedSpace G X) P_act - act_trunc| +
        |act_trunc - mod_trunc| +
        |uniformExpect (MarkedSpace G X) f_mod - mod_trunc| := by
    have h1 := abs_sub_le (uniformProb (MarkedSpace G X) P_act) act_trunc
      (uniformExpect (MarkedSpace G X) f_mod)
    have h2 := abs_sub_le act_trunc mod_trunc (uniformExpect (MarkedSpace G X) f_mod)
    rw [abs_sub_comm mod_trunc (uniformExpect (MarkedSpace G X) f_mod)] at h2
    linarith
  have hDX' : uniformProb (MarkedSpace G X) (fun φ => D < dimOf φ) < ε / 6 := hDX
  linarith

/-! ## 3. From `TheoremJointHaar` to top-field rank stability & `TheoremSimultaneousStability` -/

/-- A single cyclic factor `A_χ` has torsion Pontryagin dual (`∃ m, KilledByPiPow p k m 𝕏_χ`)
with probability → 1 whenever `TheoremJointHaar` holds and Haar cokernels are torsion a.s. -/
theorem twist_torsion_tendsto_one_of_jointHaar
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hNE : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty)
    (hJoint : TheoremJointHaar E p G)
    (k : ℕ)
    (μHaar : ∀ d : ℕ, @Measure (SkewHerm p k d) (by
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      exact borel (SkewHerm p k d)))
    (hHaar : ∀ d,
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      IsProbabilityMeasure (μHaar d) ∧ Measure.IsAddLeftInvariant (μHaar d))
    (hAS : ∀ d : ℕ,
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      μHaar d {U : SkewHerm p k d | ∃ m : ℕ, KilledByPiPow p k m (skewCoker U)} = 1)
    (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1)))) (hℓ : Function.Surjective ℓ)
    (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1)) :
    Tendsto (fun X : ℝ =>
      uniformProb (MarkedSpace G X) (fun φ =>
        let tw := twist φ
        letI := tw.dualMod
        ∃ m : ℕ, KilledByPiPow p k m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)))
      atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let (d : ℕ) : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  have hB_iso : ∀ (_prof : LocalProfile E p k)
      (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
      (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
      SameIsoClass (R := CycloRing p k) M N →
      ((∃ m : ℕ, KilledByPiPow p k m M) ↔ (∃ m : ℕ, KilledByPiPow p k m N)) :=
    fun _ M _ _ N _ _ hMN =>
      exists_congr fun m => killedByPiPow_of_sameIsoClass p k hMN
  filter_upwards [hNE, hJoint k μHaar hHaar ℓ hℓ twist ε hε] with X hXne hJ
  have hspec := hJ (fun _ M _ _ => ∃ m : ℕ, KilledByPiPow p k m M) hB_iso
  -- The model term equals `1` because `μHaar d {torsion} = 1` for every `d`.
  have hmod1 :
      uniformExpect (MarkedSpace G X) (fun φ =>
        let tw := twist φ
        letI := tw.dualMod
        let d := residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)
        (μHaar d {U : SkewHerm p k d | ∃ m : ℕ, KilledByPiPow p k m (skewCoker U)}).toReal) = 1 := by
    unfold uniformExpect
    have hfin := markedSpace_finite hKW X
    let : Fintype (MarkedSpace G X) := hfin.fintype
    have hcard_pos : (0 : ℝ) < Nat.card (MarkedSpace G X) := by
      obtain ⟨φ, hφ⟩ := hXne
      rw [Nat.card_eq_fintype_card]
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨(⟨φ, hφ⟩ : MarkedSpace G X)⟩
    have htsum :
        (∑' x : MarkedSpace G X,
          let tw := twist x.1
          letI := tw.dualMod
          let d := residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)
          (μHaar d {U : SkewHerm p k d | ∃ m : ℕ, KilledByPiPow p k m (skewCoker U)}).toReal) =
        (Nat.card (MarkedSpace G X) : ℝ) := by
      rw [tsum_fintype]
      simp only [hAS, ENNReal.toReal_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, Nat.card_eq_fintype_card]
    rw [htsum, div_self hcard_pos.ne']
  rw [Real.dist_eq]
  simpa only [hmod1] using hspec

/-- End-to-end Haar → Simultaneous Stability bridge (`abelian.tex` #L665-L693):
given `TheoremJointHaar E p G`, `ConductorSieveHyp G`, `SAV.Corollary1_10`, and a finite list
of cyclic surjections whose simultaneous torsion kills top-field rank growth (the rational
group-algebra isogeny decomposition), concludes `Statement.TheoremSimultaneousStability E p G`. -/
theorem theoremSimultaneousStability_of_jointHaar
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (hi : (residual E p).IsIrreducible) (hGp : IsPGroup p.val G)
    (hCor10 : SAV.Corollary1_10) (hSieve : ConductorSieveHyp G)
    (hJoint : TheoremJointHaar E p G)
    {ι : Type*} (I : Finset ι)
    (ks : ι → ℕ)
    (μHaar : ∀ i, ∀ d : ℕ, @Measure (SkewHerm p (ks i) d) (by
      letI : TopologicalSpace (CycloRing p (ks i)) := cycloTopology p (ks i)
      exact borel (SkewHerm p (ks i) d)))
    (hHaar : ∀ i d,
      letI : TopologicalSpace (CycloRing p (ks i)) := cycloTopology p (ks i)
      letI : MeasurableSpace (SkewHerm p (ks i) d) := borel (SkewHerm p (ks i) d)
      IsProbabilityMeasure (μHaar i d) ∧ Measure.IsAddLeftInvariant (μHaar i d))
    (hAS : ∀ i d,
      letI : TopologicalSpace (CycloRing p (ks i)) := cycloTopology p (ks i)
      letI : MeasurableSpace (SkewHerm p (ks i) d) := borel (SkewHerm p (ks i) d)
      μHaar i d {U : SkewHerm p (ks i) d | ∃ m : ℕ, KilledByPiPow p (ks i) m (skewCoker U)} = 1)
    (ℓs : ∀ i, G →* Multiplicative (ZMod (p.val ^ (ks i + 1))))
    (hℓs : ∀ i, Function.Surjective (ℓs i))
    (twists : ∀ i (φ : MarkedExt G), CyclotomicTwistData E p (ks i) ((ℓs i).comp φ.1))
    (hDecomp : ∀ φ : MarkedExt G,
      (∀ i ∈ I,
        let tw := twists i φ
        letI := tw.dualMod
        ∃ m : ℕ, KilledByPiPow p (ks i) m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) →
      Module.rank ℤ ((variety E).Point (fixedField φ)) = Module.rank ℤ ((variety E).Point ℚ)) :
    TheoremSimultaneousStability E p G := by
  -- Union bound over the finite list `I` of cyclic factors.
  have hAllTorsion :
      Tendsto (fun X : ℝ =>
        uniformProb (MarkedSpace G X) (fun φ =>
          ∀ i ∈ I,
            let tw := twists i φ
            letI := tw.dualMod
            ∃ m : ℕ, KilledByPiPow p (ks i) m (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)))
        atTop (nhds 1) := by
    clear hDecomp
    induction I using Finset.induction_on with
    | empty =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hSieve.nonempty] with X hXne
      rw [uniformProb_eq_mass (markedSpace_finite hSieve.kw X)]
      let W := (markedSpace_finite hSieve.kw X).toFinset
      have hcard_pos : (0 : ℝ) < W.card := by
        obtain ⟨φ, hφ⟩ := hXne
        exact_mod_cast Finset.card_pos.mpr ⟨φ, (markedSpace_finite hSieve.kw X).mem_toFinset.mpr hφ⟩
      simp [Frequency.mass, W, Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
    | @insert a s _ ih =>
      have ha := twist_torsion_tendsto_one_of_jointHaar E p hSieve.kw hSieve.nonempty
        hJoint (ks a) (μHaar a) (hHaar a) (hAS a) (ℓs a) (hℓs a) (twists a)
      have hand := uniformProb_and_tendsto_one (markedSpace_finite hSieve.kw) hSieve.nonempty ha ih
      refine hand.congr fun X => ?_
      congr 1
      ext φ
      simp [Finset.mem_insert]
  have hTopRank :
      Tendsto (fun X : ℝ =>
        uniformProb (MarkedSpace G X) (fun φ =>
          Module.rank ℤ ((variety E).Point (fixedField φ)) =
            Module.rank ℤ ((variety E).Point ℚ)))
        atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hAllTorsion tendsto_const_nhds ?_ ?_
    · exact Eventually.of_forall fun X =>
        uniformProb_mono (markedSpace_finite hSieve.kw X) fun φ _ h => hDecomp φ h
    · filter_upwards [hSieve.nonempty] with X hXne
      rw [uniformProb_eq_mass (markedSpace_finite hSieve.kw X)]
      let W := (markedSpace_finite hSieve.kw X).toFinset
      let w : MarkedExt G → ℝ := fun _ => (1 : ℝ) / W.card
      have hcard_pos : (0 : ℝ) < W.card := by
        obtain ⟨φ, hφ⟩ := hXne
        exact_mod_cast Finset.card_pos.mpr ⟨φ, (markedSpace_finite hSieve.kw X).mem_toFinset.mpr hφ⟩
      have hsum_one : ∑ φ ∈ W, w φ = 1 := by
        simp [w, Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
      unfold Frequency.mass
      refine le_trans ?_ (le_of_eq hsum_one)
      apply Finset.sum_le_sum
      intro φ _
      have hw : 0 ≤ w φ := by dsimp [w]; positivity
      split_ifs <;> linarith
  exact theoremSimultaneousStability_of_top_rank_and_sieve E p hi hGp hCor10 hSieve hTopRank

end JointHaarReduction

end ECPoints.Conductor

#print axioms ECPoints.Conductor.pi_mem_jacobson_bot
#print axioms ECPoints.Conductor.killedByPiPow_iff_mod_succ
#print axioms ECPoints.Conductor.exists_killedByPiPow_skewCoker_of_det_ne_zero
#print axioms ECPoints.Conductor.theoremJointHaar_of_tight_and_finite_precision
#print axioms ECPoints.Conductor.twist_torsion_tendsto_one_of_jointHaar
#print axioms ECPoints.Conductor.theoremSimultaneousStability_of_jointHaar
