import MRField.Release.QAInterpProper

/-! Explicit bounds for the list length and the complete finite palette.
There is no dependence on the conductor bound or selected matrix. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace QAInterp
open MRField MRField.Orbit MRField.Sampling MRChecks.Power
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] (A : SAV.AbVar k)

def width (p l r : ℕ) := Nat.card (MRField.killed p (Geom A)) * l + p * r

omit [NumberField k] in
theorem width_bound (p l r s : ℕ) (hs : s ≤ r) [hp : Fact p.Prime] :
    Nat.card (MRField.killed p (Geom A)) ^ l * p^s ≤ 2^(width A p l r) := by
  rw [width,pow_add,pow_mul,pow_mul]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) ?_
  exact (Nat.pow_le_pow_right hp.out.pos hs).trans
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

theorem digits_bound (p t n : ℕ) [Fact p.Prime] :
    Nat.card (Dig (Coeff.pi p t) n (Trace A p t)) ≤
      Nat.card (MRField.killed p (Geom A)) ^ n := by
  let T := Dig (Coeff.pi p t) n (Trace A p t)
  let L := level (delta p t (Geom A)) n
  have mem (x : Trace A p t) : x.val n ∈ L := by
    change (delta p t (Geom A) ^ n) (x.val n) = 0
    induction n with
    | zero => rw [pow_zero,AddMonoid.End.one_apply,x.prop.1]
    | succ n ih =>
      rw [pow_succ (delta p t (Geom A)),end_mul,← pi_smul,x.prop.2]
      exact ih
  have hf : Finite L := finite_level p t A n
  let f : T → L := fun v => ⟨(representative v).val n,mem _⟩
  have inj : Function.Injective f := by
    intro x y he
    have eq := (value_eq (representative x) (representative y) n).mp (congrArg Subtype.val he)
    exact (represented x).symm.trans (eq.trans (represented y))
  exact (Nat.card_le_card_of_injective f inj).trans (Orbit.cardinal p t A n).le

def colorBound (p m n l d : ℕ) :=
  ((p^(m+1))^l)^l *
    (((Nat.card (MRField.killed p (Geom A)) ^ n)^l) *
     ((Nat.card (MRField.killed p (Geom A)) ^ n)^d))^2

theorem colors_bound (p m t n l d : ℕ) [Fact p.Prime] :
    Nat.card (Experiment.Axes.Panel.Color (p^(m+1)) l × Paired A p t n l d) ≤
      colorBound A p m n l d := by
  have := finite_one A p t
  have := finite_digits (T := Trace A p t) (Coeff.pi p t) n
  have le := digits_bound A p t n
  unfold Paired Palette QAInterp.Color colorBound
  rw [Nat.card_prod,Experiment.Axes.Panel.colors,Nat.card_fun,Nat.card_prod,
    Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,show Nat.card Bool = 2 by simp]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul (Nat.pow_le_pow_left le _) (Nat.pow_le_pow_left le _)) _)

variable {A} {p t m l d : ℕ} [hp : Fact p.Prime]
    {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
    {s : Setup h (p^(m+1))} {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
    {a b U ε : ℝ} {x i J : ℕ}
    {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
    {r : e.Axes l} (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m)

theorem dimension_width (d : ℕ)
    (bound : ∀ b : Bool, ∃ v : F.Vertex,
      Change.dimension A (comparison F j ht b v) (comparison_lc F j ht b v) ≤ d) :
    ComparisonBound F j ht (width A p l d) := by
  intro b
  obtain ⟨v,hv⟩ := bound b
  exact ⟨v,width_bound A p l d _ hv⟩

theorem select_bound (ref : F.Vertex) (E : ByOption F) {M : ℕ} [NeZero M]
    (n d : ℕ) {δ : ℝ} (he : 0 < ε) (collision : e.NoCollisions M δ)
    (small : (l : ℝ) * δ < (ε / (colorBound A p m n l d : ℝ)) ^ (M^l)) :
    Nonempty (F.Rectangle M (optionColor F j ht ref E n d)) := by
  have := paired_finite A p t n l d
  have pos : 0 < (Nat.card
      (Experiment.Axes.Panel.Color (p^(m+1)) l × Paired A p t n l d) : ℝ) := by
    exact_mod_cast Nat.card_pos
  apply option_selected _ _ _ _ _ n d he collision
  apply small.trans_le
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_left he.le pos (by exact_mod_cast colors_bound A p m t n l d)

end QAInterp
#print axioms QAInterp.width_bound
#print axioms QAInterp.digits_bound
#print axioms QAInterp.colors_bound
#print axioms QAInterp.dimension_width
#print axioms QAInterp.select_bound
