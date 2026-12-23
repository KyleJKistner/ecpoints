import MRChecks.Compact

/-!
# Approximation of an old event on a doubled grid

The eligibility predicate is a clopen test on the entire grid. It only
needs to follow almost surely when all the copies of the old event hold.
We take the approximation before imposing that test in finite samples.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Approximation
open Set Filter MeasureTheory Topology MRChecks.Sampling MRChecks.Masked
open scoped symmDiff ENNReal BigOperators
open Finset

variable {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A F : Set Ω) {O D : Set Ω}

def corr (O : Set Ω) (q : ℝ) :=
  μ.real (A ∩ O ∩ F) - μ.real (A ∩ O) * q

theorem integral (hO : MeasurableSet O) (hF : MeasurableSet F) (q : ℝ) :
    (∫ x in A, Cylinder.centered F O q x ∂μ) = corr μ A F O q := by
  have h₁ : Integrable (F.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator hF
  have h₂ : Integrable (fun _ => q) μ := integrable_const _
  unfold Cylinder.centered corr
  rw [setIntegral_indicator hO,integral_sub h₁.integrableOn h₂.integrableOn,
    setIntegral_indicator hF,setIntegral_const,setIntegral_const]
  simp

theorem changes {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : S ∆ T ⊆ D ∆ O) : |μ.real S - μ.real T| ≤ μ.real (D ∆ O) := by
  let U : MeasuredSets μ := ⟨S,hS⟩
  let V : MeasuredSets μ := ⟨T,hT⟩
  have lo := MeasuredSets.real_sub_real_le_dist V U
  rw [dist_comm] at lo
  refine le_trans (b := dist U V) (abs_sub_le_iff.mpr
    ⟨MeasuredSets.real_sub_real_le_dist U V, lo⟩) ?_
  exact measureReal_mono h

theorem close (hA : MeasurableSet A) (hF : MeasurableSet F) (hO : MeasurableSet O)
    (hD : MeasurableSet D) {q : ℝ} (hq : |q| ≤ 1) :
    |corr μ A F O q - corr μ A F D q| ≤ 2 * μ.real (D ∆ O) := by
  have x : (A ∩ O ∩ F) ∆ (A ∩ D ∩ F) ⊆ D ∆ O := by
    rintro u (⟨⟨⟨a,o⟩,f⟩,h⟩ | ⟨⟨⟨a,d⟩,f⟩,h⟩)
    · exact Or.inr ⟨o,fun d => h ⟨⟨a,d⟩,f⟩⟩
    · exact Or.inl ⟨d,fun o => h ⟨⟨a,o⟩,f⟩⟩
  have y : (A ∩ O) ∆ (A ∩ D) ⊆ D ∆ O := by
    rintro u (⟨⟨a,o⟩,h⟩ | ⟨⟨a,d⟩,h⟩)
    · exact Or.inr ⟨o,fun d => h ⟨a,d⟩⟩
    · exact Or.inl ⟨d,fun o => h ⟨a,o⟩⟩
  unfold corr
  rw [sub_sub_sub_comm,← sub_mul,two_mul]
  refine (abs_sub _ _).trans (add_le_add (changes μ ((hA.inter hO).inter hF)
    ((hA.inter hD).inter hF) x) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans (changes μ (hA.inter hO) (hA.inter hD) y)

variable {J : Type} [Fintype J] (ρ : J → Ω → Ω) (eligible : Set Ω)

def miss (D : Set Ω) := (⋂ j, ρ j ⁻¹' D) \ eligible

theorem union (hO : MeasurableSet O) (hD : MeasurableSet D)
    (suff : (⋂ j, ρ j ⁻¹' O) ≤ᵐ[μ] eligible)
    (inv : ∀ j U, MeasurableSet U → μ (ρ j ⁻¹' U) = μ U) :
    μ.real (miss ρ eligible D) ≤ Fintype.card J * μ.real (D ∆ O) := by
  have sub : miss ρ eligible D ≤ᵐ[μ] ⋃ j, ρ j ⁻¹' (D ∆ O) := by
    filter_upwards [suff] with x hx
    rintro ⟨d,he⟩
    by_contra h
    apply he
    apply hx
    refine mem_iInter.mpr (fun j => ?_)
    by_contra hn
    exact h (mem_iUnion.mpr ⟨j,Or.inl ⟨mem_iInter.mp d j,hn⟩⟩)
  apply (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans
  refine (measureReal_iUnion_fintype_le _).trans ?_
  simp only [measureReal_def,fun j => inv j _ (hD.symmDiff hO)]
  simp

variable {p : ℕ} [Fact p.Prime]

/-- What is required at the finite level for a single clopen
approximation. The exceptional histories and the sum of the absolute
sampling errors are allowed a common error δ. -/
def FiniteTest (p d : ℕ) [Fact p.Prime] (x r δ : ℝ) : Prop :=
  ∃ (T : Trial p) (L : Law p), ∃ _d : DecidableEq L.Ω, ∃ read : Input T → Option L.Ω,
    T.dirs.length = d ∧ correlation T = x ∧
    (∀ a s, read a = some s → T.label a = L.label s) ∧
    (∀ a s, read a = some s → T.residual a = L.score s) ∧
    (𝔼 a, |Sampling.discard T L read a|) ≤ r + δ ∧
    (∑ s, |frequency T L read s - L.prob s|) ≤ δ

variable {X : Type} [TopologicalSpace Ω] [BorelSpace Ω] [HasOuterApproxClosed Ω]
    {f : Filter X} [f.NeBot] {ν : X → ProbabilityMeasure Ω} {θ : ProbabilityMeasure Ω}
    (lim : Tendsto ν f (𝓝 θ))

include lim in
omit [f.NeBot] in
theorem tendsto (a : IsClopen A) (d : IsClopen D) (b : IsClopen F) (q : ℝ) :
    Tendsto (fun x => corr (ν x : Measure Ω) A F D q) f
      (𝓝 (corr (θ : Measure Ω) A F D q)) :=
  (Compact.mass lim ((a.inter d).inter b)).sub ((Compact.mass lim (a.inter d)).mul_const _)

variable {ι : Type} [DecidableEq ι] {C : Finset (Relabel.Tag ι) → Set (Set Ω)}
    {keep avoid : Finset (Relabel.Tag ι)}

theorem combine {a b c ε : ℝ} (x : |a - b| < ε/4) (y : |b - c| < ε/4) :
    |a - c| ≤ ε := by
  have step : |a - c| ≤ |a - b| + |b - c| := by
    convert abs_add_le (a-b) (b-c) using 2
    ring
  linarith [abs_nonneg (a-b)]

set_option maxHeartbeats 300000 in
include lim in
theorem trials {d : ℕ} (hd : 0 < d)
    (hA : IsClopen A) (hF : IsClopen F) (hO : MeasurableSet O)
    (gen : Relabel.Generated (ambient := m) C)
    (inv : Relabel.Invariant (θ : Measure Ω) C O keep) (off : Disjoint keep avoid)
    (closed : ∀ I W, W ∈ C I → IsClopen W)
    (cont : ∀ j, Continuous (ρ j)) (good : IsClopen eligible)
    (suff : (⋂ j, ρ j ⁻¹' O) ≤ᵐ[(θ : Measure Ω)] eligible)
    (pres : ∀ j U, MeasurableSet U → (θ : Measure Ω) (ρ j ⁻¹' U) = (θ : Measure Ω) U)
    (supply : ∀ I D, Disjoint I avoid → D ∈ C I → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ x in f, FiniteTest p d (corr (ν x : Measure Ω) A F D (1/(p:ℝ)))
        ((ν x : Measure Ω).real (miss ρ eligible D)) δ) :
    attainable p (∫ x in A, Cylinder.centered F O (1/(p:ℝ)) x ∂(θ : Measure Ω)) := by
  let q := 1/(p:ℝ)
  have hq : |q| ≤ 1 := by
    have pos : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
    rw [abs_of_nonneg (by unfold q; positivity : 0 ≤ q)]
    exact div_le_one_of_le₀ pos (zero_le_one.trans pos)
  have ma := hA.isOpen.measurableSet
  have mf := hF.isOpen.measurableSet
  rw [integral _ A F hO mf]
  refine ⟨d,hd,?_⟩
  intro ε he
  let n := Fintype.card J
  let t := (n:ℝ) + 2
  have ht : 0 < t := by unfold t; positivity
  have e4 : 0 < ε/4 := by positivity
  obtain ⟨I,D,avoidD,dc,h⟩ := Relabel.approximate (θ : Measure Ω) gen hO inv off
    (ENNReal.ofReal_pos.mpr (div_pos e4 ht))
  have err : (θ : Measure Ω).real (D ∆ O) * t < ε/4 :=
    (lt_div_iff₀ ht).mp ((ENNReal.toReal_lt_of_lt_ofReal h))
  have hD := closed I D dc
  have md := hD.isOpen.measurableSet
  have hc := close θ A F ma mf hO md hq
  have hu := union θ ρ eligible hO md suff pres
  have tol : |corr θ A F O q - corr θ A F D q| < ε/4 := by
    apply hc.trans_lt
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (by unfold t; simp : (2:ℝ) ≤ t)
      measureReal_nonneg).trans_lt err
  have small : (θ : Measure Ω).real (miss ρ eligible D) < ε/4 := by
    apply hu.trans_lt
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num) : (n:ℝ) ≤ t)
      measureReal_nonneg).trans_lt err
  have cl : IsClopen (miss ρ eligible D) := by
    rw [miss,sdiff_eq]
    exact (isClopen_iInter_of_finite fun j => hD.preimage (cont j)).inter good.compl
  have right := (Compact.mass lim cl).eventually (gt_mem_nhds small)
  have left := (Metric.tendsto_nhds.mp (tendsto A F lim hA hD hF q) _ e4)
  obtain ⟨x,⟨b,c⟩,T,L,dec,r,len,eq,mark,score,bad,total⟩ :=
    ((left.and right).and (supply I D avoidD dc _ e4)).exists
  let _ : DecidableEq L.Ω := dec
  refine ⟨T,L,dec,r,len,?_,mark,score,?_,?_⟩
  · rw [eq]
    change dist (corr (ν x) A F D q) (corr θ A F D q) < ε/4 at b
    rw [Real.dist_eq,abs_sub_comm] at b
    exact combine tol b
  · change (ν x : Measure Ω).real (miss ρ eligible D) < ε/4 at c
    exact bad.trans (by linarith only [c,he])
  · exact total.trans (by linarith only [he])


end MRChecks.Approximation
#print axioms MRChecks.Approximation.trials
