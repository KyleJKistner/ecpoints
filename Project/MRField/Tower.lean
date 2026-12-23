import MRField.Layer
import MRField.RankCriterion

/-!
# The rank event as a union on the original conductor space

The field in the denominator always has degree p^m. Its projections
to lower orders need not have their own conductor distribution.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open SAV
open scoped Classical

open OAI.NumberTheory.Transcendence.Arith.CFT Filter
open scoped Topology
variable {k : Type} [Field k] [NumberField k] (A : AbVar k)
  {p m : ℕ} [hp : Fact p.Prime] {χ : Character k}

def submark (p m i : ℕ) (χ : Character k) := χ ^ (p ^ (m - (i+1)))

def layer (p m i : ℕ) [Fact p.Prime] (χ : Character k) : Prop :=
  ∃ h : orderOf (submark p m i χ) = p^(i+1),
    Orbit.Rising A (Character.rotation h) (Last p _)

theorem lift_growth (n : ℕ) (h : Growth A (χ ^ n).cut) : Growth A χ.cut := by
  obtain ⟨x,hx,hr⟩ := (Orbit.growth A _).mp h
  refine (Orbit.growth A _).mpr ⟨x,(Orbit.overField A _ _).mpr ?_,hr⟩
  intro g hg
  apply (Orbit.overField A _ _).mp hx
  rw [Char.mem_ker] at hg
  rw [Char.mem_ker,Char.pow_apply,hg,one_pow]

theorem layer_iff (h : orderOf χ = p^m) :
    Growth A χ.cut ↔ ∃ i < m, layer A p m i χ := by
  refine ⟨?_,?_⟩
  · induction m generalizing χ with
    | zero =>
      rw [pow_zero,orderOf_eq_one_iff] at h
      subst χ
      exact fun t => (Orbit.one A t).elim
    | succ m ih =>
      intro hb
      by_cases hs : Growth A (χ^p).cut
      · obtain ⟨i,hi,hh⟩ := ih (Character.step_order hp.out h) hs
        have he : submark p (m+1) i χ = submark p m i (χ^p) := by
          rw [submark,submark,← pow_mul,← pow_succ',
            show m+1-(i+1) = m-(i+1)+1 by omega]
        exact ⟨i,by omega,by unfold layer; rw [he]; exact hh⟩
      refine ⟨m,by omega,?_⟩
      unfold layer
      rw [show submark p (m+1) m χ = χ by simp [submark]]
      exact ⟨h,Orbit.jump A h p hb hs⟩
  · rintro ⟨i,_,h',hr⟩
    exact lift_growth A _ (Orbit.to_growth A h' _ hr)

def layerShare (p m i : ℕ) [Fact p.Prime] (X : ℕ) : ℝ :=
  fraction (marks k (p^m) X) (layer A p m i)

theorem fraction.family {α : Type} (S : ℕ → Set α) (hf : ∀ X, (S X).Finite)
    (P : α → Prop) (U : ℕ → α → Prop) (r : ℕ)
    (he : ∀ X x, x ∈ S X → (P x ↔ ∃ i < r, U i x)) :
    Tendsto (fun X => fraction (S X) P) atTop (𝓝 0) ↔
      ∀ i < r, Tendsto (fun X => fraction (S X) (U i)) atTop (𝓝 0) := by
  constructor
  · intro h i hi
    apply squeeze_zero (fun _ => fraction.nonneg _ _) _ h
    intro X
    exact fraction.mono (hf X) fun x hx hu => (he X x hx).mpr ⟨i,hi,hu⟩
  intro h
  have hz : Tendsto (fun X => ∑ i ∈ Finset.range r, fraction (S X) (U i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range r) (fun i hi => h i (Finset.mem_range.mp hi))
  apply squeeze_zero (fun _ => fraction.nonneg _ _) _ hz
  intro X
  refine (fraction.mono (hf X) ?_).trans (fraction.cover (hf X) (Finset.range r) U)
  intro x hx hg
  obtain ⟨i,hi,hi'⟩ := (he X x hx).mp hg
  exact ⟨i,Finset.mem_range.mpr hi,hi'⟩

theorem layer_criterion (hm : 0 < m) :
    QuestionA A p m ↔ ∀ i < m, Tendsto (layerShare A p m i) atTop (𝓝 0) := by
  have hf (X : ℕ) := marks_finite k X (pow_ne_zero m hp.out.ne_zero)
  exact (marked_criterion A hp.out hm).trans
    (fraction.family (marks k (p^m)) hf (fun χ => Growth A χ.cut) (fun i χ => layer A p m i χ) m fun _ _ hx => layer_iff A hx.1)

end MRField
#print axioms MRField.layer_criterion
