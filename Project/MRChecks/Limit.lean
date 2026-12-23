import MRChecks.Records
import MRChecks.Endpoint

/-!
# From records of a subsequential limit to the bound on its mass

This is the finite-precision interface to the density argument. First
minimize all lattice sizes, then minimize the dimensions of the applicable
coefficient spaces. Only the latter monotonicity is conditional on the
former sizes being unchanged. No success probabilities are inputs.
-/
noncomputable section
set_option autoImplicit false
namespace MRChecks.Limit
open MeasureTheory Filter Set MRChecks.Blocks MRChecks.Conclusion
open scoped MeasureTheory

section stabilize

variable {R I J : Type} [Preorder R] [Fintype I] [Fintype J]

def Stable (f : R → I → ℕ) (r : R) := ∀ t ≤ r, f t = f r

theorem both (u : R → I → ℕ) (v : R → J → ℕ) (base : R)
    (first : Monotone u) (second : ∀ a b, a ≤ b → u a = u b → v a ≤ v b) :
    ∃ r ≤ base, Stable u r ∧ Stable v r := by
  obtain ⟨c,hc,h⟩ := Refinement.stabilize u first base
  have law : Monotone (fun x : Set.Iic c => v x.val) := by
    intro a b hab
    exact second _ _ hab ((h a.val a.property).trans (h b.val b.property).symm)
  obtain ⟨d,_,hd⟩ := Refinement.stabilize _ law ⟨c,le_rfl⟩
  have dc : d.val ≤ c := d.property
  refine ⟨d.val,dc.trans hc,?_,?_⟩
  · intro t ht
    exact (h _ (ht.trans dc)).trans (h _ dc).symm
  · intro t ht
    exact hd ⟨t,ht.trans dc⟩ ht

end stabilize

variable {Ω : Type} {ambient : MeasurableSpace Ω} (μ : Measure Ω)
    (p : ℕ) [Fact p.Prime] {k M colors : ℕ} (S : Schedule k M colors)
    (seq : Order k → ℕ → MeasurableSpace Ω) (B : Set Ω) (cap : ℕ)

/-- All positive refinements of one color inside the low-count event.
Lattice sizes run over the finite lists of shifts and direction sets.
Dimensions run over the residual parameters and applicable faces. -/
structure Refinements where
  ι : Type
  [dec : DecidableEq ι]
  C : Finset (Relabel.Tag ι) → Set (Set Ω)
  gen : Relabel.Generated (ambient := ambient) C
  R : Type
  [order : Preorder R]
  base : R
  event : R → Set Ω
  pos : ∀ r, 0 < μ (event r)
  sub : ∀ r, event r ≤ᵐ[μ] low μ p seq B k M cap
  I : Type
  J : Type
  [fI : Fintype I]
  [fJ : Fintype J]
  lattices : R → I → ℕ
  dimensions : R → J → ℕ
  mono : Monotone lattices
  nested : ∀ a b, a ≤ b → lattices a = lattices b → dimensions a ≤ dimensions b
  color : Fin k → Fin colors
  left : R → Set (Fin k) → ℕ
  right : R → Set (Fin k) → ℕ
  lmono : ∀ r, Monotone (left r)
  rmono : ∀ r, Monotone (right r)
  bound : ∀ r D, left r D + right r D ≤ cap
  data : ∀ e, Stable lattices e → Stable dimensions e → ∀ i < M, ∀ w : Order k,
    left e (first w (S.n i)) = left e (front w (S.n i+2)) →
    right e (second w (S.n i)) = right e (front w (S.n i+2)) →
    ∀ z a b, Triple color w (S.n i) z a b →
    ∃ U : Bipair.System p k, Bipair.generates U (first w (S.n i)) (second w (S.n i)) ∧
      ∀ d ≤ 1, Bipair.detected U (first w (S.n i)) (second w (S.n i)) d →
      Nonempty (Records.Step μ C p B (event e) (seq w (S.n i+d)) (seq w (S.n i+d+1)))

attribute [instance] Refinements.dec Refinements.order Refinements.fI Refinements.fJ
variable [IsProbabilityMeasure μ]

theorem select (A : Refinements μ p S seq B cap) :
    ∃ E, 0 < μ E ∧ E ≤ᵐ[μ] low μ p seq B k M cap ∧
      Nonempty (Endpoint.Supply μ p S seq B E cap) := by
  obtain ⟨r,_,left,right⟩ := both A.lattices A.dimensions A.base A.mono A.nested
  refine ⟨A.event r, A.pos r, A.sub r, ⟨⟨A.color,A.left r,A.right r,
    A.lmono r,A.rmono r,A.bound r,?_⟩⟩⟩
  intro i hi w hl hr z a b triple
  obtain ⟨U,hg,h⟩ := A.data r left right i hi w hl hr z a b triple
  refine ⟨U,hg,fun d hd test => ?_⟩
  obtain ⟨rec⟩ := h d hd test
  exact Records.experiment μ A.C p B _ _ _ A.gen rec

/-- A mass furnished by a limit on some probability space. Quantifying
over spaces allows different precisions to use different limits. -/
def Realized (p : ℕ) [Fact p.Prime] {k M colors : ℕ}
    (S : Schedule k M colors) (cap : ℕ) (mass : ℝ) : Prop :=
  ∃ (Ω : Type) (ambient : MeasurableSpace Ω) (μ : Measure Ω), IsProbabilityMeasure μ ∧
    ∃ (seq : Order k → ℕ → MeasurableSpace Ω) (B : Set Ω),
      MeasurableSet[ambient] B ∧ mass ≤ μ.real B ∧
      (∀ w i, i < k → seq w i ≤ seq w (i+1)) ∧ (∀ w i, i ≤ k → seq w i ≤ ambient) ∧
      (0 < μ (low μ p seq B k M cap) → Nonempty (Refinements μ p S seq B cap))

theorem bound (hp : 2 < p) {a : ℝ} (h : Realized p S cap a) (large : cap ≤ M) :
    a * ((M:ℝ) - cap) ≤ 1/((p:ℝ)-1) := by
  obtain ⟨α,m,ν,prob,q,D,hd,hb,inc,le,data⟩ := h
  let _ : IsProbabilityMeasure ν := prob
  apply (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (Nat.cast_le.mpr large))).trans
  apply Endpoint.estimate ν p S q D cap hp hd inc le
  intro hlo
  obtain ⟨R⟩ := data hlo
  exact select ν p S q D cap R

end MRChecks.Limit
#print axioms MRChecks.Limit.bound
