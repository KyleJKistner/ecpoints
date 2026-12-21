import Bridge.JointHaarReduction

/-!
# Joint Haar convergence for one specified family

This is the fixed-family form of Antigravity’s finite-precision and torsion
reductions in Bridge.JointHaarReduction at eb69590. Both proofs below are
adapted from that file. The local-profile test is exactly the one in
Bridge.Statement. We bind the family before the hypotheses, so they need
only hold for the chosen action on the dual Selmer group.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 7800

namespace ECPoints.Conductor.HaarFinite

open Filter Topology MeasureTheory SAV
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Statement ECPoints.Coef ECPoints.Frequency
open ECPoints.Curve ECPoints.Stability
open scoped Classical BigOperators

variable {G : Type} [CommGroup G] [Fintype G]
  {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
  (ℓ : G →* Multiplicative (ZMod (p.val ^ (k + 1))))
  (twist : ∀ φ : MarkedExt G, CyclotomicTwistData E p k (ℓ.comp φ.1))

/-- Uniform convergence over all isomorphism-invariant tests on the
profile and the dual module, for this one marked family. -/
def JointAt : Prop :=
  haveI : Fact p.val.Prime := ⟨p.property⟩
  letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
  letI (d : ℕ) : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  ∀ (μHaar : ∀ d : ℕ, Measure (SkewHerm p k d))
    (_hHaar : ∀ d, IsProbabilityMeasure (μHaar d) ∧ Measure.IsAddLeftInvariant (μHaar d)),
      ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
        ∀ (B : LocalProfile E p k →
            (M : Type) → [AddCommGroup M] → [Module (CycloRing p k) M] → Prop)
          (_hIso : ∀ prof (M : Type) [AddCommGroup M] [Module (CycloRing p k) M]
            (N : Type) [AddCommGroup N] [Module (CycloRing p k) N],
            SameIsoClass (R := CycloRing p k) M N → (B prof M ↔ B prof N)),
          let actual :=
            uniformProb (MarkedSpace G X) (fun φ =>
              let tw := twist φ
              letI := tw.dualMod
              B (profileOf E p k (ℓ.comp φ.1))
                (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))
          let model :=
            uniformExpect (MarkedSpace G X) (fun φ =>
              let tw := twist φ
              letI := tw.dualMod
              let d := residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)
              (μHaar d {U : SkewHerm p k d |
                B (profileOf E p k (ℓ.comp φ.1)) (skewCoker U)}).toReal)
          |actual - model| < ε

/-- This is an exact factorization of the earlier statement by family. -/
theorem joint_iff_all_families :
    TheoremJointHaar E p G ↔
      ∀ (j : ℕ) (L : G →* Multiplicative (ZMod (p.val ^ (j + 1)))),
        Function.Surjective L →
          ∀ f : ∀ φ : MarkedExt G, CyclotomicTwistData E p j (L.comp φ.1), JointAt L f := by
  constructor
  · intro h j L hL f μ hμ
    exact h j μ hμ L hL f
  · intro h j μ hμ L hL f
    exact h j L hL f μ hμ

def TightAt : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ᶠ X : ℝ in atTop,
    uniformProb (MarkedSpace G X) (fun φ =>
      let tw := twist φ
      letI := tw.dualMod
      D < residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)) < ε

/-- Only the chosen family needs the two arithmetic estimates. -/
theorem jointAt_of_finite_precision
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hNE : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty)
    (hFG : ∀ φ : MarkedExt G,
      let tw := twist φ
      letI := tw.dualMod
      Module.Finite (CycloRing p k) (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val))
    (hTight : TightAt ℓ twist)
    (hHaarTail :
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI (d : ℕ) : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      ∀ (μHaar : ∀ d : ℕ, Measure (SkewHerm p k d))
        (_hHaar : ∀ d, IsProbabilityMeasure (μHaar d) ∧ Measure.IsAddLeftInvariant (μHaar d))
        (d : ℕ) (ε : ℝ), 0 < ε → ∃ m : ℕ,
        (μHaar d {U : SkewHerm p k d | ¬ KilledByPiPow p k m (skewCoker U)}).toReal < ε)
    (hFinPrec :
      letI : TopologicalSpace (CycloRing p k) := cycloTopology p k
      letI (d : ℕ) : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
      ∀ (μHaar : ∀ d : ℕ, Measure (SkewHerm p k d))
        (_hHaar : ∀ d, IsProbabilityMeasure (μHaar d) ∧ Measure.IsAddLeftInvariant (μHaar d))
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
    JointAt ℓ twist := by
  have : Fact p.val.Prime := ⟨p.property⟩
  intro μHaar hHaar ε hε
  let : TopologicalSpace (CycloRing p k) := cycloTopology p k
  let (d : ℕ) : MeasurableSpace (SkewHerm p k d) := borel (SkewHerm p k d)
  let dimOf (φ : MarkedExt G) : ℕ :=
    let tw := twist φ
    letI := tw.dualMod
    residualDim p k (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val)
  -- Step 1: Dimension cutoff `D` with `P(d_χ > D) < ε / 6`.
  obtain ⟨D, hD⟩ := hTight (ε / 6) (by linarith)
  -- Step 2: Uniform precision `m` with Haar tail `< ε / 6` for all `d ≤ D`.
  have hm_exists : ∃ m : ℕ, ∀ d ≤ D,
      (μHaar d {U : SkewHerm p k d | ¬ KilledByPiPow p k m (skewCoker U)}).toReal < ε / 6 := by
    have hchoice : ∀ d : Fin (D + 1), ∃ m : ℕ,
        (μHaar d.1 {U : SkewHerm p k d.1 | ¬ KilledByPiPow p k m (skewCoker U)}).toReal < ε / 6 :=
      fun d => hHaarTail μHaar hHaar d.1 (ε / 6) (by linarith)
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
    exact hFinPrec μHaar hHaar d (m + 1) _ hδpos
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
        (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) := hFG φ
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
        (tw.abVar.SelInf ℚ p.val →+ SAV.Selmer.QpZp p.val) := hFG φ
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

/-- Haar torsion transfers to this family on the original marked sample. -/
theorem torsion_of_jointAt
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (hNE : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty)
    (hJoint : JointAt ℓ twist)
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
      μHaar d {U : SkewHerm p k d | ∃ m : ℕ, KilledByPiPow p k m (skewCoker U)} = 1) :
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
  filter_upwards [hNE, hJoint μHaar hHaar ε hε] with X hXne hJ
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

end ECPoints.Conductor.HaarFinite

#print axioms ECPoints.Conductor.HaarFinite.joint_iff_all_families
#print axioms ECPoints.Conductor.HaarFinite.jointAt_of_finite_precision
#print axioms ECPoints.Conductor.HaarFinite.torsion_of_jointAt
