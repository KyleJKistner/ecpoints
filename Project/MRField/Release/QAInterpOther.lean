import MRField.Release.QAInterpLifts
import MRField.Release.QAInterpFiniteness

/-! Comparison with a vertex Selmer group, including every base change
and every completion in Change.allowed. The finite reserve is fixed
before the construction of the panel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

namespace QAInterp
open MRField MRField.Orbit MRField.Sampling
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local Filter
open scoped Classical

variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)
    {p t m l : ℕ} [hp : Fact p.Prime]

theorem finite_exceptions (p : ℕ) [Fact p.Prime] :
    {w : Site k | ¬ FiniteFrob A p w.resPrime}.Finite := by
  have ht : Tendsto (fun w : Site k => w.resPrime) cofinite cofinite :=
    fun _ hs => Set.Finite.preimage' hs fun r _ =>
      (FinPlace.finite_resPrime (Arch.number k) r.val).subset fun _ h => congrArg Subtype.val h
  exact eventually_cofinite.mp (ht.eventually (eventually_finiteFrob A p))

def exceptions (p : ℕ) [Fact p.Prime] : Finset (Site k) :=
  bad A p ∪ (finite_exceptions A p).toFinset

theorem contains_bad (p : ℕ) [Fact p.Prime] :
    bad A p ⊆ exceptions A p := Finset.subset_union_left

theorem good_frob {w : Site k} (hw : w ∉ exceptions A p) :
    FiniteFrob A p w.resPrime :=
  Classical.byContradiction fun h =>
    hw (Finset.mem_union_right _ ((finite_exceptions A p).mem_toFinset.mpr h))

theorem setup_for_tests {K : IntermediateField ℚ ℂ} [NumberField K]
    (h : Arch.number k ≤ K) [(GKrel (Arch.number k) K).Normal] (p m : ℕ) [Fact p.Prime]
    (extra : Finset (Site k)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (hl : Arch.number k ≤ L)
      (s : Auxiliary.Setup hl (p^(m+1))), K ≤ L ∧ extra ⊆ s.S ∧ exceptions A p ⊆ s.S := by
  obtain ⟨L,hL,hl,s,e,sub⟩ := Auxiliary.chosen h (p^(m+1)) (extra ∪ exceptions A p)
  exact ⟨L,hL,hl,s,e,Finset.subset_union_left.trans sub,Finset.subset_union_right.trans sub⟩

variable {A}
theorem unramified_group (D : Marks k) (χ : Character k) (w : Site k)
    (h : w ∉ Cond.ram (Arch.idele k χ)) :
    ∀ g ∈ Ambient.inertiaRegion (D.emb w) k, χ g = 1 := by
  have := OAI.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  rw [Cond.mem_ram,not_not] at h
  rw [← D.above w] at h
  have hu := (Match.unramified_iff (D.emb w) (GalChar.match_hecke (Arch.marks k χ))).mp h
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  exact hu g hg

open Primes Auxiliary Primes.Cells
variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
    {s : Setup h (p^(m+1))} {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
    {a b U ε : ℝ} {x i J : ℕ}
    {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
    {r : e.Axes l} (D : Marks k) (F : r.Panel e.event)
    (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (side : Bool) (v : F.Vertex)

abbrev comparison := signed side (F.χ v) (layer_order F j ht v)

theorem comparison_lc : IsLocallyConstant (comparison F j ht side v) :=
  signed_lc _ _ _

theorem covered_fixed {L : Type} [Field L] [Algebra k L] (f : SAV.Lift k k L)
    {w : Site k} (hf : Factors f D w) (hw : w ∈ fixed F) :
    Covered (support D F) (fixedAction F j ht ref side) (comparison F j ht side v) f := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨⟨w,hw⟩,a,fun g => ⟨ha g,signed_eq side (layer_order F j ht ref)
    (layer_order F j ht v) _ (fixed_eq D F ref v ⟨w,hw⟩ _ (ha g))⟩⟩

theorem other_tests (odd : Odd p) (reserve : exceptions A p ⊆ s.S) (tame : TameOn D F) :
    OtherTests A (support D F) (fixedAction F j ht ref side) (awayTests D F)
      (comparison F j ht side v) (frobs D F v) (comparison_lc F j ht side v) := by
  intro z hz L _ _ _ f u hcov
  cases u with
  | infinite u => exact infinite_test odd u _ z.prop.1 (first_killed z.prop)
  | finite u =>
    let a := ((SAV.Place.finite u).lift k).comp f
    obtain ⟨w,_,hf⟩ := finite_factors D u a
    have hw : w ∉ fixed F := fun h => hcov (covered_fixed D F j ht ref side v a hf h)
    have hs : w ∉ exceptions A p := fun h => hw (.inl (reserve h))
    have rb := (contains_bad A p).trans reserve
    by_cases h : ∃ i, F.prime (v i) = w
    · obtain ⟨i,rfl⟩ := h
      exact moving_test D F rb tame z.prop v hz i a hf
    have hu := unramified_group D (F.χ v) w (outside_ram F v w hw (not_exists.mp h))
    apply test_of_factors a hf z.prop.1
    apply unram_boundary A z.prop.1 (n := 1)
    · rw [level.mem,pow_one]
      exact z.prop.2.1 _
    · exact safe_out A (fun h => hs (contains_bad A p h))
    · exact good_frob A hs (D.emb w) _ (pow_ne_zero _ hp.out.ne_zero)
    · exact fun g hg => signed_one side (layer_order F j ht v) _ (hu g hg)
    exact panel_unram D F rb tame z.prop hw

variable {d : ℕ}

theorem lists_of_comparisons (odd : Odd p) (reserve : exceptions A p ⊆ s.S)
    (tame : TameOn D F)
    (bound : ∀ side : Bool, ∃ v : F.Vertex,
      Nat.card (MRField.killed p (Geom A)) ^ l *
        p ^ Change.dimension A (comparison F j ht side v) (comparison_lc F j ht side v) ≤ 2^d) :
    Lists D F j ht ref (chosenLists D F j ht ref d) := by
  apply chosen_valid
  intro side
  obtain ⟨u,hu⟩ := bound side
  exact ⟨_,_,_,other_tests D F j ht ref side u odd reserve tame,hu⟩

theorem ready (odd : Odd p) (reserve : exceptions A p ⊆ s.S)
    (bound : ∀ side : Bool, ∃ v : F.Vertex,
      Nat.card (MRField.killed p (Geom A)) ^ l *
        p ^ Change.dimension A (comparison F j ht side v) (comparison_lc F j ht side v) ≤ 2^d) :
    (∀ w ∉ fixed F, Quiet A p ((tameMarks k).τ w)) ∧
    Lists (tameMarks k) F j ht ref (chosenLists (tameMarks k) F j ht ref d) :=
  ⟨panel_quiet A _ _ ((contains_bad A p).trans reserve),
    lists_of_comparisons _ F j ht ref odd reserve (panel_tame F) bound⟩

end QAInterp
#print axioms QAInterp.setup_for_tests
#print axioms QAInterp.covered_fixed
#print axioms QAInterp.other_tests
#print axioms QAInterp.lists_of_comparisons
#print axioms QAInterp.ready
