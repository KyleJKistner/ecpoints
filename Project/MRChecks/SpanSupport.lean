import MRChecks.Patterns
import MRChecks.Joint

/-!
# Simultaneous isolation at a stabilized refinement

The support of a slot consists of its nonanchor tags. A gate is the
relabeling of one given joint-span event, with the desired slot taken as
the variable vertex. Only implications on individual finite configurations
are used for extracting witnesses. No support or independence assumption
about the joint span at the selected event is required.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.SpanSupport
open Set Filter MeasureTheory MRChecks.Relabel MRChecks.Tags MRChecks.Predicate
open MRChecks.Patterns MRChecks.Slots MRChecks.Differences Submodule
open scoped MeasureTheory

variable {ι Ω L S K V : Type} [DecidableEq ι] [amb : MeasurableSpace Ω]
    {μ : Measure Ω} {C : Tests ι Ω} {A : Action C μ} {x : Vertex ι}
    {E : Family ι Ω} (O : Record ι Ω L) (r : Cut A x E)
    [Field K] [AddCommGroup V] [Module K V] (tags : S → Finset (Tag ι))
    (H : S → Finset ι) (vals : S → L → Set V)

def points (j : S) : Set V := {v | ∃ l ∈ seen O r (H j), v ∈ vals j l}

def spaces (K : Type) [Field K] [Module K V] (j : S) :=
  span K (points O r H vals j)

variable (J : Submodule K (S → V))

def Extracts (j : S) (v : V) :=
  ∃ f : (Tag ι → Bool) → S → V,
    (∀ z ∈ corners (fun _ => false) (fun _ => true) (tags j).toList, f z ∈ J) ∧
    (∀ i t, t ∉ tags i → Misses t (fun z => f z i)) ∧
    delta (fun _ => false) (tags j).toList (fun z => f z j) (fun _ => true) = v

/-- The last implication reanchors copies at a single argument of the
original coefficient functions. The gate fixes the rest of the grid. -/
structure Gate (Y : Set Ω) (j : S) where
  aux : Finset (Tag ι)
  free : ∀ i, (i,x i) ∉ aux
  cond : Family ι Ω
  regular : Regular A aux cond
  σ : Perm ι
  ok : Directions σ
  agrees : Y ≤ᵐ[μ] A.act σ ⁻¹' (r.event x ∩ cond x)
  copy : ∀ y a, Clean (r.aux ∪ aux) (H j) y a → ∀ᵐ u ∂μ,
    u ∈ Patch.all (fun z => r.event z ∩ cond z) y a (H j) →
    ∀ v ∈ vals j (O (H j) y a u), Extracts tags J j v

variable {O r tags H vals J} {Y : Set Ω} {j : S}

theorem realizes (frozen : Fixed O r) (hY : 0 < μ Y)
    (gate : Gate O r tags H vals J Y j) :
    points O r H vals j ⊆ leading tags J j := by
  have pos : 0 < μ (r.event x ∩ gate.cond x) := by
    rw [← (A.pres _ gate.ok).measure_preimage
      ((r.reg.meas x).inter (gate.regular.meas x)).nullMeasurableSet]
    exact hY.trans_le (measure_mono_ae gate.agrees)
  rintro v ⟨l,hl,hv⟩
  rw [← preserved O r frozen gate.free gate.regular pos (H j)] at hl
  obtain ⟨y,a,hya,positive⟩ := hl
  obtain ⟨u,⟨inbox,read⟩,lift⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae positive.ne'
    (ae_restrict_of_ae (gate.copy y a hya))
  change O (H j) y a u = l at read
  obtain ⟨f,hf,skip,eq⟩ := lift inbox v (read.symm ▸ hv)
  exact extract tags J j v f hf skip eq

variable [Fintype S] [DecidableEq S]

theorem simultaneous (frozen : Fixed O r) (hY : 0 < μ Y)
    (inj : Function.Injective tags)
    (bound : ∀ y ∈ J, ∀ i, y i ∈ spaces O r H vals K i)
    (gate : ∀ j, (∀ l, vals j l = ∅) ∨ Nonempty (Gate O r tags H vals J Y j)) :
    Joint.isolates (spaces O r H vals K) J := by
  apply isolate tags _ _ inj bound
  intro i
  apply span_mono
  rcases gate i with off|g
  · rintro v ⟨l,_,hv⟩
    rw [off] at hv
    exact False.elim hv
  · exact realizes frozen hY g.some

omit [Fintype S] [DecidableEq S] in
/-- Only positive pieces of the joint record distribution need witnesses.
For the remaining ones the estimate follows by a countable union. -/
theorem cover {I : Type} [Countable I] (Z target : Set Ω) (R : Ω → I)
    (good : ∀ i, 0 < μ (Z ∩ {z | R z = i}) → Z ∩ {z | R z = i} ≤ᵐ[μ] target) :
    Z ≤ᵐ[μ] target := by
  have g : ∀ᵐ z ∂μ, ∀ i : I, z ∈ Z ∩ {z | R z = i} → z ∈ target := by
    apply ae_all_iff.mpr
    intro i
    by_cases h : μ (Z ∩ {z | R z = i}) = 0
    · apply ae_le_set.mpr
      exact measure_mono_null sdiff_subset h
    · exact good i (pos_iff_ne_zero.mpr h)
  filter_upwards [g] with z hz
  exact fun h => hz (R z) ⟨h,rfl⟩

theorem eligible {I : Type} [Countable I] (frozen : Fixed O r)
    (inj : Function.Injective tags) (Z target : Set Ω) (record : Ω → I)
    (joint : I → Submodule K (S → V))
    (bound : ∀ i, 0 < μ (Z ∩ {z | record z = i}) →
      ∀ y ∈ joint i, ∀ j, y j ∈ spaces O r H vals K j)
    (gates : ∀ i, 0 < μ (Z ∩ {z | record z = i}) →
      ∀ j, (∀ l, vals j l = ∅) ∨
        Nonempty (Gate O r tags H vals (joint i) (Z ∩ {z | record z = i}) j))
    (suff : ∀ i, Joint.isolates (spaces O r H vals K) (joint i) →
      Z ∩ {z | record z = i} ≤ᵐ[μ] target) :
    Z ≤ᵐ[μ] target := by
  apply cover Z target record
  intro i h
  exact suff i (simultaneous frozen h inj (bound i h) (gates i h))

end MRChecks.SpanSupport
#print axioms MRChecks.SpanSupport.eligible
