import Bridge.HaarFiniteFrequencyTransfer

/-!
# High probability on varying finite samples

Convergence of observables on the dependent sum permits ordinary
filter calculus. Vanishing failure probability permits empty fibres.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Margin
open Filter Finset
open scoped Topology Classical


open ECPoints.PowerLocal.Conditioning
open ECPoints.Conductor.HaarFinite.Tame (prob_cover)
variable {X : Type*} {Ω : X → Type*} {l : Filter X}

theorem empty_prob {A : Type*} : prob (fun _ : A => False) = 0 := by
  simp [prob]

theorem prob_le {A : Type*} [Finite A] {P Q : A → Prop}
    (h : ∀ a, P a → Q a) : prob P ≤ prob Q := by
  let := Fintype.ofFinite A
  simpa only [empty_prob,add_zero] using prob_cover (P := P) (Q := Q)
    (R := fun _ => False) (fun x hx => Or.inl (h x hx))

variable [∀ x, Finite (Ω x)]

def typical (Ω : X → Type*) [∀ x, Finite (Ω x)] (l : Filter X) :
    Filter (Σ x, Ω x) where
  sets := {s | Tendsto (fun x => prob (fun a : Ω x => (⟨x,a⟩ : Sigma Ω) ∉ s)) l (𝓝 0)}
  univ_sets := by
    simpa only [Set.mem_ofPred_eq,Set.mem_univ,not_true_eq_false,empty_prob] using
      (tendsto_const_nhds (x := (0:ℝ)) (f := l))
  sets_of_superset := by
    intro s t hs hst
    exact squeeze_zero (fun _ => prob_nonneg _) (fun _ =>
      prob_le fun _ h a => h (hst a)) hs
  inter_sets := by
    intro s t hs ht
    have step : Tendsto (fun x => prob (fun a : Ω x => (⟨x,a⟩ : Sigma Ω) ∉ s) +
        prob (fun a : Ω x => (⟨x,a⟩ : Sigma Ω) ∉ t)) l (𝓝 0) := by
      simpa only [zero_add] using Tendsto.add hs ht
    refine squeeze_zero (fun _ => prob_nonneg _) (fun x => ?_) step
    let := Fintype.ofFinite (Ω x)
    exact prob_cover (fun a h => not_and_or.mp h)

theorem typically {P : (Σ x, Ω x) → Prop} :
    (∀ᶠ a in typical Ω l, P a) ↔
      Tendsto (fun x => prob (fun y : Ω x => ¬P ⟨x,y⟩)) l (𝓝 0) := Iff.rfl

theorem exceptional {P : (Σ x, Ω x) → Prop} :
    (∀ᶠ a in typical Ω l, ¬P a) ↔
      Tendsto (fun x => prob (fun y : Ω x => P ⟨x,y⟩)) l (𝓝 0) := by
  simp only [typically,not_not]

theorem sample_index : Tendsto Sigma.fst (typical Ω l) l := by
  refine tendsto_def.mpr fun s hs => typically.mpr ?_
  apply (tendsto_const_nhds (x := (0:ℝ))).congr'
  filter_upwards [hs] with x hx
  change 0 = prob (fun _ : Ω x => ¬ x ∈ s)
  simp only [hx,not_true_eq_false,empty_prob]

theorem sample_limit {f : (Σ x, Ω x) → ℝ} {a : ℝ} :
    Tendsto f (typical Ω l) (𝓝 a) ↔
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun x => prob (fun y : Ω x => ε ≤ |f ⟨x,y⟩ - a|)) l (𝓝 0) := by
  simp only [Metric.tendsto_nhds,Real.dist_eq,typically,not_lt]

end ECPoints.Curve.Sampling.Moments.Counts.Margin

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.empty_prob
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.prob_le
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.typical

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.typically
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.exceptional
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.sample_index
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Margin.sample_limit
