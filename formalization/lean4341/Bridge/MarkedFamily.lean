import Bridge.Inertia
import Bridge.Sieve
import Bridge.DivisionFields

/-!
# Stability in a family of marked fields

One fixed abstract group suffices. A sieve may count a larger sample
than the fields under study, for example all conductor markings before
retaining only surjections. The comparison uses compatible weights.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
open scoped Classical Topology

namespace ECPoints
open Reduction Frequency Filter Conductor

namespace Marked
variable {G ι α : Type*} [Group G] (F : ι → Fields) [∀ i, IsGalois ℚ (F i)]
  (σ : ∀ i, Gal(F i/ℚ) ≃* G) (X : Finset G)

omit [∀ i, IsGalois ℚ (F i)] in
include σ in
theorem common [Finite G] (i : ι) : Exponent (F i) (Nat.card G) := by
  intro g
  apply (σ i).injective
  rw [map_pow,map_one]
  exact pow_card_eq_one'

variable (A : ℝ → Finset ι) (v : ℝ → ι → ℝ)

/-- The finite-set comparison permits nonsurjective maps in D.
The constant b accounts for a different normalization of the sample. -/
def Covered (g : G) : Prop :=
  ∃ (m : ℕ) (_ : NeZero m) (S : PrimeSet) (D : ℝ → ℝ) (C : PrimeSet → ℝ → ℝ)
      (b : ℝ), 0 < b ∧ Sieve m S D C ∧
    ∀ T : PrimeSet, (∀ p ∈ T, p ∉ S ∧ (p.val : ZMod m) = 1) →
      ∀ᶠ t in atTop,
        mass (A t) (v t) (fun i => ∀ p ∈ T, g ∉ inertiaImage (σ i) p) ≤ b * (C T t / D t)

private theorem mass_nonneg (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (P : ι → Prop) : 0 ≤ mass s w P :=
  Finset.sum_nonneg (fun i hi => by split <;> simp [hw i hi])

theorem frequent (hw : ∀ t i, i ∈ A t → 0 ≤ v t i)
    (hc : ∀ g ∈ X, Covered F σ A v g) : Frequent F σ X atTop A v := by
  intro U g hg
  obtain ⟨m,hm,S,D,C,b,hb,hs,hc'⟩ := hc g hg
  have hp := hs.pos
  have hs' : Sieve m (S ∪ U) D C := by
    refine ⟨hp,hs.empty,fun q hq => hs.scale q (fun h => hq (Finset.mem_union_left _ h)),?_⟩
    intro T ht q hq
    exact hs.split T (fun p h =>
      ⟨fun e => (ht p h).1 (Finset.mem_union_left _ e),(ht p h).2⟩) q
      (fun e => hq (Finset.mem_union_left _ e))
  let f t := mass (A t) (v t) (fun i => Missing (σ i) U g)
  have hn (t) : 0 ≤ f t := mass_nonneg _ _ (hw t) _
  have ht : Tendsto (fun t => f t / b) atTop (𝓝 0) := by
    refine hs'.negligible _ (Eventually.of_forall fun t => div_nonneg (hn t) hb.le) ?_
    intro T ht
    have hm' := hc' T (fun p h => ⟨fun e => (ht p h).1 (Finset.mem_union_left _ e),
      (ht p h).2⟩)
    filter_upwards [hm'] with t htt
    rw [div_le_iff₀ hb, mul_comm]
    apply le_trans _ htt
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : Missing (σ i) U g
    · have e : ∀ p ∈ T, g ∉ inertiaImage (σ i) p :=
        fun p h' => h p (fun e => (ht p h').1 (Finset.mem_union_right _ e))
      rw [ite_eq_left h,ite_eq_left e]
    · rw [ite_eq_right h]
      split <;> simp [hw t i hi]
  simpa only [div_mul_cancel₀ _ hb.ne',zero_mul] using ht.mul_const b

end Marked

namespace Curve
open Marked

variable {G ι α : Type*} [Group G] (E : WeierstrassCurve ℚ) [E.IsElliptic]
  (F : ι → Fields) [∀ i, NumberField (F i)] [∀ i, IsGalois ℚ (F i)]
  (l : Filter α) (A : α → Finset ι) (v : α → ι → ℝ)
  (hw : ∀ t i, i ∈ A t → 0 ≤ v t i)

include hw in
theorem uniform_error {d : ℕ} (hd : 0 < d) (he : ∀ i, Exponent (F i) d)
    (hb : ∀ B : Fields, B ≠ ⊥ → FiniteDimensional ℚ B →
      Tendsto (fun t => mass (A t) (v t) (fun i => B ≤ F i)) l (𝓝 0)) :
    Tendsto (fun t => rankMass E F A v t - stableMass E F A v t) l (𝓝 0) := by
  obtain ⟨T,ht,hb',h⟩ := rank_to_points E hd
  apply transfer (fun i => rank E ℚ = rank E (F i)) (fun i => AllStable E (F i))
    (fun B i => B ≤ F i) l A v hw ht.toFinset (fun i hs => hs.1.2.1)
  · exact fun i ha => h (F i) (he i) (fun B hb => ha B (ht.mem_toFinset.mpr hb))
  · intro B ht'
    exact hb B (hb' B (ht.mem_toFinset.mp ht')).1 (hb' B (ht.mem_toFinset.mp ht')).2

variable [Finite G] (σ : ∀ i, Gal(F i/ℚ) ≃* G) (X : Finset G)
  (hx : Subgroup.closure (X : Set G) = ⊤)

omit [∀ i, NumberField (F i)] in
include hw hx in
theorem saturation_error (hf : Frequent F σ X l A v) :
    Tendsto (fun t => mass (A t) (v t)
      (fun i => ¬Division.Saturated (Stability.up (variety E) ℚ (F i)))) l (𝓝 0) := by
  obtain ⟨T,ht,hb,h⟩ := exact_obstructions E (Nat.card_pos (α := G))
  have ne (B : Fields) (hB : B ∈ ht.toFinset) :
      Tendsto (fun t => mass (A t) (v t) (fun i => B ≤ F i)) l (𝓝 0) := by
    obtain ⟨hne,hfin⟩ := hb B (ht.mem_toFinset.mp hB)
    exact sparse F σ X hx l A v hw hf B hne
  have h' := transfer (fun i => ¬Division.Saturated (Stability.up (variety E) ℚ (F i)))
    (fun _ => False) (fun B i => B ≤ F i) l A v hw ht.toFinset (fun _ hf => hf.elim)
    (fun i ha hn => hn ((h (F i) (common F σ i)).mpr
      (fun B hB => ha B (ht.mem_toFinset.mpr hB)))) ne
  have hz (t : α) : mass (A t) (v t) (fun _ => False) = 0 := by simp [mass]
  simpa only [hz,sub_zero] using h'

include hw hx in
theorem marked_frequency (hf : Frequent F σ X l A v) (c : ℝ) :
    Tendsto (rankMass E F A v) l (𝓝 c) ↔ Tendsto (stableMass E F A v) l (𝓝 c) := by
  apply same_limit l
  refine uniform_error E F l A v hw Nat.card_pos (common F σ) ?_
  intro B hB hfin
  exact sparse F σ X hx l A v hw hf B hB

include hx in
theorem conductor_frequency (W : ℝ → Finset ι) (w : ℝ → ι → ℝ)
    (hn : ∀ t i, i ∈ W t → 0 ≤ w t i)
    (hc : ∀ g ∈ X, Covered F σ W w g) (c : ℝ) :
    Tendsto (rankMass E F W w) atTop (𝓝 c) ↔ Tendsto (stableMass E F W w) atTop (𝓝 c) :=
  marked_frequency E F atTop W w hn σ X hx (frequent F σ X W w hn hc) c

end Curve
end ECPoints

#print axioms ECPoints.Marked.frequent
#print axioms ECPoints.Curve.uniform_error
#print axioms ECPoints.Curve.saturation_error
#print axioms ECPoints.Curve.marked_frequency
#print axioms ECPoints.Curve.conductor_frequency
