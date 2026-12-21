import Bridge.ConductorSpace

/-!
# End-to-end conductor-sieve reduction of `Statement.TheoremSimultaneousStability`

Wires `Bridge.ConductorWeights`, `Bridge.ConductorSieve`, and `Bridge.ConductorSpace`
directly into the locked target `ECPoints.Statement.TheoremSimultaneousStability`:
- `old_up_iff_rational`: equates `Displacement.Old` on `SAV.AbVar` points and
  Weierstrass `Pt` points over any `F : Reduction.Fields` (no `--sha` needed).
- `frequent_of_conductor_sieve`: discharges `ECPoints.Marked.Frequent` on
  `Statement.MarkedSpace G X` directly from `ConductorSieve.conductorSieve` and
  `Sieve.negligible`.
- `uniformProb_and_tendsto_one`: elementary probability union bound
  (`P(A) → 1 ∧ P(B) → 1 → P(A ∧ B) → 1`) on finite sample sets.
- `theoremSimultaneousStability_of_top_rank_and_sieve`: proves
  `ECPoints.Statement.TheoremSimultaneousStability E p G` from top-field rank
  stability, the conductor-sieve comparison bound, Kronecker–Weber, and
  `SAV.Corollary1_10`.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace ECPoints.Conductor

open Filter Topology SAV
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Statement ECPoints.Marked ECPoints.Reduction ECPoints.Frequency
open ECPoints.Curve ECPoints.Stability
open scoped Classical

section StabilityReduction

variable {G : Type} [CommGroup G] [Fintype G]

attribute [local instance] isGalois_fixedField

/-- `Displacement.Old` agrees for `SAV.AbVar` scheme points `Stability.up (variety E) ℚ F`
and concrete Weierstrass points `Reduction.rational E F`. -/
theorem old_up_iff_rational (E : WeierstrassCurve ℚ) [E.IsElliptic] (F : Reduction.Fields) :
    Displacement.Old (Stability.up (variety E) ℚ F) ↔
      Displacement.Old (Reduction.rational E F) := by
  have hcomm : ∀ x : (variety E).Point ℚ,
      points E F (Stability.up (variety E) ℚ F x) =
        Reduction.rational E F (points E ℚ x) := fun x =>
    points_map E (IsScalarTower.toAlgHom ℚ ℚ F) x
  constructor
  · intro hS y hy
    obtain ⟨y, rfl⟩ := (points E F).surjective y
    obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
    have ht : n • y = 0 := (points E F).injective
      ((map_nsmul (points E F) n y).trans (hny.trans (map_zero _).symm))
    obtain ⟨x, hx⟩ := hS y (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, ht⟩)
    exact ⟨points E ℚ x, (hcomm x).symm.trans (congrArg (points E F) hx)⟩
  · intro hR y hy
    obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
    have ht : IsOfFinAddOrder (points E F y) :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mpr
        ⟨n, hn, by rw [← map_nsmul, hny, map_zero]⟩
    obtain ⟨x, hx⟩ := hR (points E F y) ht
    obtain ⟨x, rfl⟩ := (points E ℚ).surjective x
    exact ⟨x, (points E F).injective ((hcomm x).trans hx)⟩

/-- Discharges `ECPoints.Marked.Frequent` directly from `ConductorSieve.conductorSieve`
and `Sieve.negligible`, without needing `--sha` or `MarkedFamily`. -/
theorem frequent_of_conductor_sieve
    (S : PrimeSet) {c : ℝ} (hD : HasLogPowerAsymptotic (D_sum G S) (tau G - 1) c)
    (hKW : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f)
    (X_gen : Finset G) (hXne : ∀ g ∈ X_gen, g ≠ 1)
    (hBound : ∀ g ∈ X_gen, ∃ b : ℝ, 0 < b ∧
      ∀ T : PrimeSet,
        (∀ q ∈ T, q ∉ sieveExclude G S ∧ (q.val : ZMod (Monoid.exponent G)) = 1) →
        ∀ᶠ X : ℝ in atTop,
          let W := (markedSpace_finite hKW X).toFinset
          let w : MarkedExt G → ℝ := fun _ => (1 : ℝ) / W.card
          Frequency.mass W w (fun φ => ∀ q ∈ T, g ∉ Marked.inertiaImage (galEquiv φ) q) ≤
            b * (A_sum G S (Nat.totient (orderOf g) : ℝ) T X / D_sum G S X)) :
    let W : ℝ → Finset (MarkedExt G) := fun X => (markedSpace_finite hKW X).toFinset
    let w : ℝ → MarkedExt G → ℝ := fun X _ => (1 : ℝ) / (W X).card
    Frequent (fixedField (G := G)) (galEquiv (G := G)) X_gen atTop W w := by
  intro W w U g hg
  have hg1 : g ≠ 1 := hXne g hg
  have hSieve := conductorSieve G S hD hg1
  have hSieveU : Sieve (Monoid.exponent G) (sieveExclude G S ∪ U)
      (D_sum G S) (A_sum G S (Nat.totient (orderOf g) : ℝ)) := by
    refine ⟨hSieve.pos, hSieve.empty,
      fun q hq => hSieve.scale q (fun h => hq (Finset.mem_union_left _ h)), ?_⟩
    intro T hT q hq hqmod hqT
    exact hSieve.split T
      (fun r hr => ⟨fun h => (hT r hr).1 (Finset.mem_union_left _ h), (hT r hr).2⟩)
      q (fun h => hq (Finset.mem_union_left _ h)) hqmod hqT
  obtain ⟨b, hb, hbg⟩ := hBound g hg
  have : NeZero (Monoid.exponent G) :=
    ⟨Monoid.exponent_ne_zero.mpr ⟨Fintype.card G, Fintype.card_pos, fun x => pow_card_eq_one⟩⟩
  let f : ℝ → ℝ := fun X =>
    Frequency.mass (W X) (w X) (fun φ => Missing (galEquiv φ) U g)
  have hf_nn : ∀ X, 0 ≤ f X := fun X =>
    Finset.sum_nonneg fun φ _ => by dsimp [w]; split_ifs <;> positivity
  have hdiv : Tendsto (fun X => f X / b) atTop (𝓝 0) := by
    refine hSieveU.negligible _ (Eventually.of_forall fun X => div_nonneg (hf_nn X) hb.le) ?_
    intro T hT
    have hT' : ∀ q ∈ T, q ∉ sieveExclude G S ∧ (q.val : ZMod (Monoid.exponent G)) = 1 :=
      fun q hq => ⟨fun h => (hT q hq).1 (Finset.mem_union_left _ h), (hT q hq).2⟩
    filter_upwards [hbg T hT'] with X hX
    rw [div_le_iff₀ hb, mul_comm]
    refine le_trans ?_ hX
    apply Finset.sum_le_sum
    intro φ _
    by_cases hm : Missing (galEquiv φ) U g
    · have hall : ∀ q ∈ T, g ∉ Marked.inertiaImage (galEquiv φ) q :=
        fun q hq => hm q (fun h => (hT q hq).1 (Finset.mem_union_right _ h))
      simp only [hm, ↓reduceIte]
      split_ifs
      exact le_rfl
    · simp only [hm, ↓reduceIte]
      split_ifs <;> positivity
  simpa only [div_mul_cancel₀ _ hb.ne', zero_mul] using hdiv.mul_const b

/-- Elementary union bound on finite uniform probability spaces:
if `P(A) → 1` and `P(B) → 1`, then `P(A ∧ B) → 1`. -/
theorem uniformProb_and_tendsto_one {α : Type*} {S : ℝ → Set α}
    (hFin : ∀ X, (S X).Finite) (hNE : ∀ᶠ X in atTop, (S X).Nonempty)
    {P Q : α → Prop}
    (hP : Tendsto (fun X => uniformProb (S X) P) atTop (𝓝 1))
    (hQ : Tendsto (fun X => uniformProb (S X) Q) atTop (𝓝 1)) :
    Tendsto (fun X => uniformProb (S X) (fun x => P x ∧ Q x)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun X => uniformProb (S X) P + uniformProb (S X) Q - 1)
      atTop (𝓝 (1 + 1 - 1)) := (hP.add hQ).sub tendsto_const_nhds
  norm_num at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hNE] with X hXne
    rw [uniformProb_eq_mass (hFin X) P, uniformProb_eq_mass (hFin X) Q,
        uniformProb_eq_mass (hFin X) (fun x => P x ∧ Q x)]
    let W := (hFin X).toFinset
    let w : α → ℝ := fun _ => (1 : ℝ) / W.card
    have hcard_pos : (0 : ℝ) < W.card := by
      obtain ⟨x, hx⟩ := hXne
      exact_mod_cast Finset.card_pos.mpr ⟨x, (hFin X).mem_toFinset.mpr hx⟩
    have hsum_one : ∑ x ∈ W, w x = 1 := by
      simp [w, Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
    have hpt : ∀ x ∈ W,
        (if P x then w x else 0) + (if Q x then w x else 0) - w x ≤
          if P x ∧ Q x then w x else 0 := by
      intro x _
      have hw : 0 ≤ w x := by dsimp [w]; positivity
      by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq, hw]
    unfold Frequency.mass
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum_one] at hsum
    refine hsum.trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
    by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp, hq, w, W]
  · filter_upwards [hNE] with X hXne
    rw [uniformProb_eq_mass (hFin X)]
    let W := (hFin X).toFinset
    let w : α → ℝ := fun _ => (1 : ℝ) / W.card
    have hcard_pos : (0 : ℝ) < W.card := by
      obtain ⟨x, hx⟩ := hXne
      exact_mod_cast Finset.card_pos.mpr ⟨x, (hFin X).mem_toFinset.mpr hx⟩
    have hsum_one : ∑ x ∈ W, w x = 1 := by
      simp [w, Finset.sum_const, nsmul_eq_mul, hcard_pos.ne']
    unfold Frequency.mass
    refine le_trans ?_ (le_of_eq hsum_one)
    apply Finset.sum_le_sum
    intro x _
    have hw : 0 ≤ w x := by dsimp [w]; positivity
    split_ifs <;> linarith

/-- Monotonicity of `uniformProb` on finite sets. -/
theorem uniformProb_mono {α : Type*} {S : Set α} (hS : S.Finite) {P Q : α → Prop}
    (himp : ∀ x ∈ S, P x → Q x) :
    uniformProb S P ≤ uniformProb S Q := by
  rw [uniformProb_eq_mass hS P, uniformProb_eq_mass hS Q]
  unfold Frequency.mass
  apply Finset.sum_le_sum
  intro x hx
  have hw : (0 : ℝ) ≤ (1 : ℝ) / hS.toFinset.card := by positivity
  by_cases hp : P x
  · have hq : Q x := himp x (hS.mem_toFinset.mp hx) hp
    simp [hp, hq]
  · simp only [hp, ↓reduceIte]
    split_ifs <;> linarith

/-- Explicit analytic conductor-counting & sieve-comparison hypothesis for a finite
abelian group `G` (`abelian.tex` §1.2). -/
structure ConductorSieveHyp (G : Type) [CommGroup G] [Fintype G] : Type where
  kw : ∀ φ : MarkedExt G, ∃ f : ℕ, 0 < f ∧ fixedField φ ≤ cyclotomicSubfield f
  nonempty : ∀ᶠ X : ℝ in atTop, (MarkedSpace G X).Nonempty
  exclude : PrimeSet
  const : ℝ
  asymptotic : HasLogPowerAsymptotic (D_sum G exclude) (tau G - 1) const
  gens : Finset G
  gens_closure : Subgroup.closure (gens : Set G) = ⊤
  gens_ne_one : ∀ g ∈ gens, g ≠ 1
  sieve_bound : ∀ g ∈ gens, ∃ b : ℝ, 0 < b ∧
    ∀ T : PrimeSet,
      (∀ q ∈ T, q ∉ sieveExclude G exclude ∧ (q.val : ZMod (Monoid.exponent G)) = 1) →
      ∀ᶠ X : ℝ in atTop,
        let W := (markedSpace_finite kw X).toFinset
        let w : MarkedExt G → ℝ := fun _ => (1 : ℝ) / W.card
        Frequency.mass W w (fun φ => ∀ q ∈ T, g ∉ Marked.inertiaImage (galEquiv φ) q) ≤
          b * (A_sum G exclude (Nat.totient (orderOf g) : ℝ) T X / D_sum G exclude X)

/-- Main L4 reduction theorem: reduces `ECPoints.Statement.TheoremSimultaneousStability E p G`
(simultaneous stability of `E(J) = E(ℚ)`, Mordell–Weil rank, `p^∞`-Selmer corank, and
`Sha[p^∞]`-finiteness across ALL intermediate fields `J`) to top-field Mordell–Weil rank
stability on `MarkedSpace G X`, given `ConductorSieveHyp G` and `SAV.Corollary1_10`. -/
theorem theoremSimultaneousStability_of_top_rank_and_sieve
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (hi : (residual E p).IsIrreducible) (hGp : IsPGroup p.val G)
    (hCor10 : SAV.Corollary1_10) (hSieve : ConductorSieveHyp G)
    (hTopRank :
      Tendsto (fun X : ℝ =>
        uniformProb (MarkedSpace G X) (fun φ =>
          Module.rank ℤ ((variety E).Point (fixedField φ)) =
            Module.rank ℤ ((variety E).Point ℚ)))
        atTop (nhds 1)) :
    TheoremSimultaneousStability E p G := by
  have hFreq := frequent_of_conductor_sieve hSieve.exclude hSieve.asymptotic
    hSieve.kw hSieve.gens hSieve.gens_ne_one hSieve.sieve_bound
  have hOldRat := oldTorsion_tendsto_one_of_frequent E hSieve.kw hSieve.nonempty
    hSieve.gens hSieve.gens_closure hFreq
  have hOldUp : Tendsto (fun X : ℝ =>
      uniformProb (MarkedSpace G X) (fun φ =>
        Displacement.Old (Stability.up (variety E) ℚ (fixedField φ))))
      atTop (nhds 1) := by
    refine hOldRat.congr fun X => ?_
    congr 1
    ext φ
    exact (old_up_iff_rational E (fixedField φ)).symm
  have hBoth := uniformProb_and_tendsto_one (markedSpace_finite hSieve.kw) hSieve.nonempty
    hTopRank hOldUp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hBoth tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun X => ?_
    exact uniformProb_mono (markedSpace_finite hSieve.kw X) fun φ _ ⟨hr, ho⟩ =>
      stabilityEvent_of_top_rank_and_old E p hi hGp hCor10 φ hr ho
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
    calc
      ∑ φ ∈ W, (if StabilityEvent E p φ then w φ else 0) ≤ ∑ φ ∈ W, w φ := by
        apply Finset.sum_le_sum
        intro φ _
        have hw : 0 ≤ w φ := by dsimp [w]; positivity
        split_ifs <;> linarith
      _ = 1 := hsum_one

end StabilityReduction

end ECPoints.Conductor

#print axioms ECPoints.Conductor.old_up_iff_rational
#print axioms ECPoints.Conductor.frequent_of_conductor_sieve
#print axioms ECPoints.Conductor.theoremSimultaneousStability_of_top_rank_and_sieve
