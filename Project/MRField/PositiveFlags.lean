import MRField.SelectedVertex

/-! # Simultaneous conditions on the corners and lower faces of an observed flag -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace MRField.Arrays.Sequence
open Set Filter MeasureTheory Topology MRChecks MRChecks.Relabel MRChecks.Tags
open MRChecks.Patterns MRChecks.ArrayLaw
open scoped Classical MeasureTheory
variable {k colors : ℕ} {ε : ℝ} {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    (T : Sequence k ε) (m : T.Program Γ Λ) (palette : Γ → Fin k → Fin colors)
    (x : Vertex (Fin k)) {g : Filter ℕ} [g.NeBot]
    {θ : ProbabilityMeasure (Records k Γ Λ)} (lim : Tendsto (T.law m) g (𝓝 θ))
local notation "S" => description (L := Λ) palette
local notation "μ" => (θ : Measure (Records k Γ Λ))


variable {a : Action (description (L := Λ) palette).C (θ : Measure (Records k Γ Λ))}
    {base : Predicate.Family (Fin k) (Records k Γ Λ)}
    (r : Cut a x base) (i : Γ) (H : Finset (Fin k)) (v : Λ) (y u : Vertex (Fin k))

def conditions : Set (Records k Γ Λ) :=
  {ω | (S).flag H y u ω = v} ∩
    ⋂ I : H.powerset, (S).code i (Patch.corner y u I.val) ∩
      {ω | (S).flag I.val y u ω ∈ seen (S).flag r I.val}

theorem conditions_closed : IsClopen (conditions palette x r i H v y u) := by
  refine IsClopen.inter (coordinate (face H y u) {z : Output Γ Λ | z.value = v}).1 ?_
  apply isClopen_iInter_of_finite
  intro I
  exact ((S).piece i _).inter
    (coordinate (face I.val y u) {z : Output Γ Λ | z.value ∈ seen (S).flag r I.val}).1

theorem conditions_pos (selected : ∀ w, r.event w ≤ᵐ[μ] (S).code i w)
    (hv : v ∈ seen (S).flag r H) :
    ∃ y u, Clean r.aux H y u ∧ 0 < μ (conditions palette x r i H v y u) := by
  obtain ⟨y,u,good,pos⟩ := hv
  refine ⟨y,u,good,pos.trans_le (measure_mono_ae ?_)⟩
  have sub : ∀ᵐ ω ∂μ, ∀ I : H.powerset,
      ω ∈ r.event (Patch.corner y u I) → ω ∈ (S).code i (Patch.corner y u I) :=
    ae_all_iff.mpr fun _ => selected _
  have known : ∀ᵐ ω ∂μ, ∀ I : H.powerset, ω ∈ Patch.all r.event y u I.val →
      (S).flag I.val y u ω ∈ seen (S).flag r I.val :=
    ae_all_iff.mpr fun I => recorded (S).flag r
      ⟨good.1,fun j hj => good.2 j (Finset.mem_powerset.mp I.property hj)⟩
  filter_upwards [sub,known] with ω hw hk
  intro hω
  refine ⟨hω.2,mem_iInter.mpr fun I => ⟨hw I (hω.1 _ I.property),hk I ?_⟩⟩
  intro J hJ
  exact hω.1 J (Finset.mem_powerset.mpr
    ((Finset.mem_powerset.mp hJ).trans (Finset.mem_powerset.mp I.property)))

omit [g.NeBot] in
include lim in
theorem observed_avoiding {A : Set (Records k Γ Λ)} (cl : IsClopen A) (pos : 0 < μ A)
    (safe : ∀ d, Options (T.X d) → Prop)
    (rare : Tendsto (fun d => (draw (T.X d)).real {z | ¬ safe d z}) g (𝓝 0)) :
    ∀ᶠ d in g, ∃ z, safe d z ∧ ((m d).rules (T.event d)).record z ∈ A := by
  have hp : 0 < (μ).real A := ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
  filter_upwards [rare.eventually_lt (Compact.mass lim cl) hp] with d hd
  let t := (m d).rules (T.event d)
  change (draw (T.X d)).real _ < ((draw (T.X d)).map t.record).real A at hd
  rw [Measure.real,Measure.real,Measure.map_apply t.measurable cl.isOpen.measurableSet] at hd
  by_contra h
  have sub : t.record ⁻¹' A ⊆ {z | ¬ safe d z} := fun z hz ha => h ⟨z,ha,hz⟩
  exact hd.not_ge (measureReal_mono sub (measure_ne_top _ _))

end MRField.Arrays.Sequence
#print axioms MRField.Arrays.Sequence.conditions_pos
#print axioms MRField.Arrays.Sequence.observed_avoiding
