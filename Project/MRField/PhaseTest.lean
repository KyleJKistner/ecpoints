import MRField.CenteredPhase

/-!
# Comparing a joint law of labels and scores with its uniform average
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace MRField.Phase
open MRChecks MRChecks.Masked MRChecks.Sampling Finset
open scoped BigOperators Classical
variable {p : ℕ} [Fact p.Prime] {X : Type} [Fintype X] {δ r : ℝ}

def UniformLabel (keep : X → Prop) (label : X → ZMod p) (score : X → ℝ) (δ : ℝ) :=
  ∀ f : ZMod p → ℝ → ℝ, (∀ a b, |f a b| ≤ 1) →
    |𝔼 x, if keep x then f (label x) (score x) - (𝔼 a, f a (score x)) else 0| ≤ δ

def difference (L : Law p) (f : ZMod p → ℝ → ℝ) (w : L.Ω) :=
  f (L.label w) (L.score w) - 𝔼 a, f a (L.score w)

theorem range_difference (L : Law p) {f : ZMod p → ℝ → ℝ}
    (hf : ∀ a b, |f a b| ≤ 1) (w : L.Ω) :
    |difference L f w| ≤ 2 := by
  apply (abs_sub _ _).trans
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact add_le_add (hf _ _) ((abs_expect_le _ _).trans (expect_le univ_nonempty fun _ _ => hf _ _))

theorem zero_difference (L : Law p) (f : ZMod p → ℝ → ℝ) :
    (𝔼 w, difference L f w) = 0 := by
  have he (a : ZMod p) :
      (𝔼 w, f (L.label w + a) (L.score w)) = 𝔼 w, f (L.label w) (L.score w) := by
    obtain ⟨e,h⟩ := L.shift a
    exact Fintype.expect_equiv e _ _ fun w => by rw [(h w).1,(h w).2.1]
  have hg (w : L.Ω) : (𝔼 a, f (L.label w + a) (L.score w)) = 𝔼 a, f a (L.score w) :=
    Fintype.expect_equiv (Equiv.addLeft (L.label w)) _ _ fun _ => rfl
  simp only [difference,expect_sub_distrib]
  have aux := expect_comm (univ : Finset (ZMod p)) (univ : Finset L.Ω)
    (fun a w => f (L.label w + a) (L.score w))
  simp only [he,hg,Fintype.expect_const] at aux
  exact sub_eq_zero.mpr aux

variable (T : Trial p) (keep : Input T → Prop)

abbrev Values (T : Trial p) := ↥(Set.range T.residual)

def val (x : Input T) : Values T := ⟨T.residual x, x,rfl⟩

abbrev modelLaw (hb : ∀ x, |T.residual x| ≤ 1) : Law p where
  Ω := ZMod p × Values T
  label := Prod.fst
  prob s := 𝔼 x, if keep x then 𝔼 a : ZMod p, if (a,val T x) = s then (1:ℝ) else 0 else 0
  score s := s.2.val
  bounded := by
    rintro ⟨a,u,x,rfl⟩
    exact hb x
  shift := by
    intro a
    refine ⟨Equiv.prodCongr (Equiv.addRight a) (Equiv.refl _),?_⟩
    rintro ⟨s,v⟩
    refine ⟨rfl,rfl,expect_congr rfl fun x _ => ?_⟩
    split
    · apply Fintype.expect_equiv (Equiv.addRight a).symm
      intro t
      have e : t + -a = s ↔ t = s + a := by rw [← sub_eq_add_neg,sub_eq_iff_eq_add]
      simp [e]
    · rfl

variable (hb : ∀ x, |T.residual x| ≤ 1)
def report (x : Input T) : Option (modelLaw T keep hb).Ω :=
  if keep x then some (T.label x,val T x) else none

def discrepancy (s : (modelLaw T keep hb).Ω) :=
  frequency T (modelLaw T keep hb) (report T keep hb) s - (modelLaw T keep hb).prob s

theorem gap (f : ZMod p × Values T → ℝ) :
    (∑ s, discrepancy T keep hb s * f s) =
      𝔼 x, if keep x then f (T.label x,val T x) - (𝔼 a, f (a,val T x)) else 0 := by
  unfold discrepancy frequency
  simp only [modelLaw,report,← expect_sub_distrib,expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro x _
  by_cases h : keep x
  · simp only [h,ite_true,Option.some.injEq,sub_mul,sum_sub_distrib,expect_mul]
    rw [← expect_sum_comm]
    simp
  simp [h]

end MRField.Phase
#print axioms MRField.Phase.gap
#print axioms MRField.Phase.zero_difference
