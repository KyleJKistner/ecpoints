import MRField.Release.Bridge.CyclicAbsolute

/-!
# The scalar reciprocity hyperplane

For every number field, odd prime and finite set of finite places,
absolute Tate H² classes supported there are in bijection with tuples
of sum zero. The class on the restricted Galois group inflates to a
supported class. In particular, its local invariants also sum to zero.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace ECPoints.Global.Cyclic
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CFT
open Procyclic LocalCyclic Selmer Selmer.Bar Selmer.Primitive Selmer.ScalarRealization Topology Function

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {p : ℕ} [Fact p.Prime]

variable (S : Set (FinPlace K))

section
variable [Fintype S]

theorem absolute_sum (odd : 2 < p) (u : (absoluteConditions K p).H2) (hu : Supported S u) :
    ∑ v : S, evaluate (pointAt v.val) odd u = 0 := by
  obtain ⟨y,hy,sur,test⟩ := DegreeTest.exists_test odd (Set.toFinite S)
  obtain ⟨a,off,rfl⟩ := represented y hy odd sur test u hu
  refine (Finset.sum_congr rfl fun v _ => evaluate_pointAt y hy odd test v a).trans ?_
  exact diagonal_sum y hy odd sur test a off

theorem absolute_exact (odd : 2 < p) (b : S → ZMod p) :
    (∃! u : (absoluteConditions K p).H2, Supported S u ∧
      ∀ v : S, evaluate (pointAt v.val) odd u = b v) ↔ ∑ v, b v = 0 := by
  constructor
  · rintro ⟨u,⟨hu,e⟩,_⟩
    exact (Finset.sum_congr rfl fun v _ => (e v).symm).trans (absolute_sum S odd u hu)
  intro hb
  obtain ⟨y,hy,sur,test⟩ := DegreeTest.exists_test odd (Set.toFinite S)
  obtain ⟨a,off,ha⟩ := prescribed_diagonal y hy odd sur test b hb
  have hu := (supported_iff y hy a).mpr off
  have e (v : S) := (evaluate_pointAt y hy odd test v a).trans (ha v)
  refine ⟨_,⟨hu,e⟩,fun w hw => supported_ext odd hw.1 hu ?_⟩
  exact fun v => (hw.2 v).trans (e v).symm

end

variable (away : ∀ v ∉ S, ¬(FinPlace.resPrime v).val ∣ p)
local notation "π" => QuotientGroup.mk' (ramKernel S)

def inflate : (quotientConditions S away).H2 →ₗ[ZMod p] (absoluteConditions K p).H2 :=
  ScalarRealization.res π (quotientConditions S away) (absoluteConditions K p)
    (fun _ => QuotientGroup.continuous_mk.continuousAt)

theorem inflate_supported (u : (quotientConditions S away).H2) :
    Supported S (inflate S away u) := by
  obtain ⟨z,rfl⟩ := (quotientConditions S away).cls_surjective u
  obtain ⟨hz,hd⟩ := mem_cycles.mp z.property
  intro q _ j hj
  exact (restrict_zero j (pull π (fun _ => QuotientGroup.continuous_mk.continuousAt)
    (quotientTate S p away) z)).mpr (inflation_solvable S away hz hd j hj)

def coordinate (odd : 2 < p) (v : S) : (localConditions S away v).H2 ≃ₗ[ZMod p] ZMod p :=
  invariant (pointAt v.val) (completionConditions (K := K) _) odd

theorem coordinate_inflation (odd : 2 < p) (u : (quotientConditions S away).H2) (v : S) :
    coordinate S away odd v (tateLocalization S away u v) =
      evaluate (pointAt v.val) odd (inflate S away u) := by
  obtain ⟨z,rfl⟩ := (quotientConditions S away).cls_surjective u
  rfl

theorem global_sum [Fintype S] (odd : 2 < p) (u : (quotientConditions S away).H2) :
    ∑ v : S, coordinate S away odd v (tateLocalization S away u v) = 0 :=
  (Finset.sum_congr rfl fun v _ => coordinate_inflation S away odd u v).trans
    (absolute_sum S odd _ (inflate_supported S away u))

/-- Input used by the compact support and polarization arguments. -/
theorem scalar_reciprocity [Fintype S] (odd : 2 < p) :
    ∃ I : ∀ v, (localConditions S away v).H2 →ₗ[ZMod p] ZMod p,
      (∀ v, Injective (I v)) ∧
        ∀ a : (quotientConditions S away).H2, ∑ v : S, I v
          (ScalarRealization.res ((Procyclic.places S).loc v) (quotientConditions S away)
            (localConditions S away v) ((Procyclic.places S).cont v) a) = 0 :=
  ⟨fun v => (coordinate S away odd v).toLinearMap,
   fun v => (coordinate S away odd v).injective,global_sum S away odd⟩

/-- Descending supported absolute classes is precisely the remaining
surjectivity issue for the hyperplane on the restricted group. -/
theorem descent_iff [Fintype S] (odd : 2 < p) :
    (∀ u : (absoluteConditions K p).H2, Supported S u →
      ∃ w, inflate S away w = u) ↔
    (∀ b : S → ZMod p, ∑ v, b v = 0 → ∃ w : (quotientConditions S away).H2,
      ∀ v, coordinate S away odd v (tateLocalization S away w v) = b v) := by
  constructor
  · intro h b hb
    obtain ⟨u,⟨hu,he⟩,_⟩ := (absolute_exact S odd b).mpr hb
    obtain ⟨w,rfl⟩ := h u hu
    exact ⟨w,fun v => (coordinate_inflation S away odd w v).trans (he v)⟩
  intro h u hu
  obtain ⟨w,hw⟩ := h _ (absolute_sum S odd u hu)
  exact ⟨w,supported_ext odd (inflate_supported S away w) hu
    (fun v => (coordinate_inflation S away odd w v).symm.trans (hw v))⟩

end ECPoints.Global.Cyclic

#print axioms ECPoints.Global.Cyclic.absolute_exact
#print axioms ECPoints.Global.Cyclic.scalar_reciprocity
#print axioms ECPoints.Global.Cyclic.descent_iff
