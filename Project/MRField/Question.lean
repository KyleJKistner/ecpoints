import MRField.Cover
import MRField.Fractions
import MRField.Exceptional
import MRChecks.Stability

/-!
# Question A with its actual fields, conductor, points and ranks

The count and rank hypotheses here are *not* part of Question A. We
separate the exact statement, the equivalence under a counting estimate
and the sufficient finite-experiment criterion.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

open SAV MRChecks
open scoped Topology
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)

def QuestionA (p a : ℕ) : Prop :=
  Tendsto (fun X : ℕ => fraction (fields k (p ^ a) X) (Stable A)) atTop (𝓝 1)

def rankShare (p a X : ℕ) : ℝ := fraction (fields k (p ^ a) X) (Growth A)

structure Separation (k : Type) [Field k] [NumberField k] (p m : ℕ) : Prop where
  full : ∀ᶠ X in atTop, (marks k (p ^ (m+1)) X).Nonempty
  drop : ∀ C : ℕ, 0 < C →
    Tendsto (fun X : ℕ => ((allMarks k (p ^ m) (X*C)).ncard : ℝ) /
      (marks k (p ^ (m+1)) X).ncard) atTop (𝓝 0)

variable {p m : ℕ} (hp : p.Prime) (sep : Separation k p m)

include hp sep

theorem fixed_field (B : Ext k) (hb : B ≠ ⊥) :
    Tendsto (fun X => fraction (fields k (p ^ (m+1)) X) (fun L => B ≤ L)) atTop (𝓝 0) := by
  obtain ⟨C,hc,bd⟩ := cover_count hp hb m
  have h := (sep.drop C hc).const_mul ((p ^ (m+1) : ℕ) : ℝ)
  rw [mul_zero] at h
  apply squeeze_zero (fun _ => fraction.nonneg _ _) _ h
  intro X
  rw [← marking _ _ (pow_ne_zero _ hp.ne_zero),← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast bd X

theorem discrepancy :
    Tendsto (fun X => 1 - fraction (fields k (p ^ (m+1)) X) (Stable A)
      - rankShare A p (m+1) X) atTop (𝓝 0) := by
  let d := p ^ (m+1)
  have hd : d ≠ 0 := pow_ne_zero _ hp.ne_zero
  obtain ⟨bad,hb,cover⟩ := exceptions A d
  let U := fun B : Ext k => fun L : Ext k => B ≤ L
  have h : Tendsto (fun X => ∑ B ∈ bad, fraction (fields k d X) (U B)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum bad (fun B hB => fixed_field hp sep B (hb B hB).1)
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [sep.full] with X hx
    have hf := fields_finite k X hd
    have hn : (fields k d X).Nonempty := (fields_image k X d).symm ▸ hx.image _
    rw [← fraction.compl hf hn,sub_nonneg]
    apply fraction.mono hf
    rintro L ⟨⟨fd,gal,_,e⟩,_⟩ gain
    exact (cover L e.le).mpr (.inl gain)
  · filter_upwards [sep.full] with X hx
    have hf := fields_finite k X hd
    have hn : (fields k d X).Nonempty := (fields_image k X d).symm ▸ hx.image _
    rw [← fraction.compl hf hn,sub_le_iff_le_add',rankShare]
    refine le_trans (fraction.mono hf ?_) ((fraction.union _ _ _).trans
      (add_le_add le_rfl (fraction.cover hf bad U)))
    rintro L ⟨⟨fd,gal,_,e⟩,_⟩ changed
    exact (cover L e.le).mp changed

theorem rank_iff : QuestionA A p (m+1) ↔
    Tendsto (rankShare A p (m+1)) atTop (𝓝 0) := by
  have h := discrepancy A hp sep
  constructor
  · intro ha
    unfold QuestionA at ha
    have z := (ha.const_sub 1).sub h
    simpa only [sub_self,sub_sub_cancel] using z
  · intro hr
    have z := (h.add hr).const_sub 1
    simpa only [QuestionA,sub_add_cancel,sub_sub_cancel,zero_add,sub_zero] using z

theorem via_experiments (ho : 2 < p) [Fact p.Prime]
    (D : Stability.Input atTop p (rankShare A p (m+1))) : QuestionA A p (m+1) := by
  apply (rank_iff A hp sep).mpr
  exact Density.vanish atTop p ho _
    (Eventually.of_forall fun _ => fraction.nonneg _ _)
    (Conductor.reduction atTop p (Stability.reduce atTop p D))

end MRField
#print axioms MRField.discrepancy
#print axioms MRField.rank_iff
#print axioms MRField.via_experiments
