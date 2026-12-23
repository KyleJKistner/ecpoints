import MRChecks.PointDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Fixed subfields force a drop in the counting exponent

Use t(X) = log X and v(X) = X/log X. This notation also handles the
trivial subgroup, whose count is bounded. The hypotheses are growth
estimates for a full sample and for the finitely many proper-subgroup
events forced by a fixed nonrational point.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Proper
open MRChecks.Points MRChecks.PointDensity MeasureTheory Filter
open scoped Topology BigOperators

/-- Sum the contribution of each nonidentity inertia generator. The
terms in the application are 1/[K_h:K] at an element of order p^h. -/
theorem drop {G : Type} [AddGroup G] [Fintype G] (H : AddSubgroup G)
    [DecidablePred (· ∈ H)] (small : H ≠ ⊤) (w : G → ℝ)
    (pos : ∀ g, g ≠ 0 → 0 < w g)
    {s t : ℕ} (hs : (s:ℝ) = ∑ g, if g ∈ H then w g else 0)
    (ht : (t:ℝ) = ∑ g, w g) : s < t := by
  have miss : ∃ g, g ∉ H := by
    by_contra! all
    exact small (top_unique (fun g _ => all g))
  obtain ⟨g,hg⟩ := miss
  apply (Nat.cast_lt (α := ℝ)).mp
  rw [hs,ht]
  apply Finset.sum_lt_sum
  · intro a _
    split
    · exact le_rfl
    · rename_i notin
      exact (pos a (fun he => notin (he.symm ▸ H.zero_mem))).le
  · refine ⟨g,Finset.mem_univ g,?_⟩
    rw [ite_eq_right hg]
    exact pos g (fun h => hg (h.symm ▸ H.zero_mem))

variable {I X : Type} [MeasurableSpace I] (f : Filter X) (μ : X → Measure I)

/-- The positive factor in the full count absorbs compatibility and
the fixed multiplicity of markings. -/
structure Count where
  t : X → ℝ
  v : X → ℝ
  total : X → ℝ
  exponent : ℕ
  c : ℝ
  pos : 0 < c
  growth : Tendsto t f atTop
  start : ∀ᶠ x in f, 0 < v x ∧ c * (v x * t x ^ exponent) ≤ total x

variable {f} (q : Count f)

def Scarce (U : Set I) : Prop :=
  ∃ (d : ℕ) (C : ℝ), d < q.exponent ∧ 0 ≤ C ∧
  ∀ᶠ x in f, (μ x).real U * q.total x ≤ C * (q.v x * q.t x ^ d)

theorem decay {U : Set I} (rate : Scarce μ q U) :
    Tendsto (fun x => (μ x).real U) f (𝓝 0) := by
  obtain ⟨d,C,drop,hc,h⟩ := rate
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    ((tendsto_const_nhds (x := C/q.c)).div_atTop q.growth)
  filter_upwards [q.start,h,q.growth.eventually (eventually_ge_atTop (1:ℝ))] with x hx hb ht
  have tp := zero_lt_one.trans_le ht
  have cp := q.pos
  have vp := hx.1
  have pos : 0 < q.c * (q.v x * q.t x ^ q.exponent) := by positivity
  apply le_of_mul_le_mul_right _ pos
  apply (mul_le_mul_of_nonneg_left hx.2 measureReal_nonneg).trans
  apply hb.trans
  have lt := pow_le_pow_right₀ ht (show d+1 ≤ q.exponent from drop)
  have aux := mul_le_mul_of_nonneg_left lt hc
  rw [pow_succ] at aux
  field_simp
  linarith

variable {P : Type} [AddCommGroup P] (D : Family P I)

def FixedSubfields : Prop :=
  ∀ y ∉ D.base, ∃ s : Finset (Set I), hit D y ⊆ ⋃ E ∈ s, E ∧ ∀ E ∈ s, Scarce μ q E

theorem thin [∀ x, IsProbabilityMeasure (μ x)] (h : FixedSubfields μ q D) : Thin D f μ := by
  intro y hy
  obtain ⟨s,sub,tests⟩ := h y hy
  have lim : Tendsto (fun x => ∑ U ∈ s, (μ x).real U) f (𝓝 0) := by
    simpa using tendsto_finsetSum s (fun U hu => decay μ q (tests U hu))
  apply squeeze_zero (fun _ => measureReal_nonneg) _ lim
  intro x
  apply le_trans _ (measureReal_biUnion_finset_le s (fun U => U))
  exact measureReal_mono sub (measure_ne_top _ _)

variable [∀ x, IsProbabilityMeasure (μ x)] {p : ℕ} [Fact p.Prime]

/-- The full point result, subject to the arithmetic inputs. -/
theorem stability (hp : 2 < p) (hit : FixedSubfields μ q D)
    (input : Conductor.Input f p (rank D μ)) :
    Tendsto (fixed D μ) f (𝓝 1) :=
  PointDensity.stable _ _ _ _ hp (thin μ q D hit) input

theorem local_data (hp : 2 < p) (hit : FixedSubfields μ q D)
    (input : Conductor.Input f p (rank D μ))
    (B : X → Set I) (me : MeasurableSet (equal D))
    {γ : ℝ} (pos : 0 < γ) (lower : ∀ᶠ x in f, γ ≤ (μ x).real (B x)) :
    Tendsto (fun x => (μ x).real (equal D ∩ B x) / (μ x).real (B x)) f (𝓝 1) :=
  restrict_event f μ _ _ me (stability μ q D hp hit input) pos lower

end MRChecks.Proper
#print axioms MRChecks.Proper.stability
#print axioms MRChecks.Proper.local_data
