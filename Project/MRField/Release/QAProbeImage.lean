import MRField.Probe

/-! Small images for the actual marked panel. The common menu can contain
arbitrarily many other histories of unrelated sizes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace QAProbe
open MRField MRField.Sampling MRField.Sampling.Experiment.Axes.Panel
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Sites MRField.Euler
open MRField.Primes.Cells MRField.Symbols Local Finset IntermediateField
open scoped Classical

variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {n : ℕ} [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {a b U ε : ℝ} {x i J l t B : ℕ} {E : Character k → Prop}
  {e : Experiment s c E x U a b i J ε} {r : e.Axes l}
  {P : e.Vector → Prop} (F : r.Panel P)

abbrev outgoingMap := groupMap s.primitive (inc h) F.poles

/-- Rational primes under all the completed old boxes and the fixed reserve. -/
def support (v : Fin t → F.Vertex) : Finset Nat.Primes :=
  F.excluded ∪ univ.image (fun d : Fin t × e.T => (e.site (F.put (v d.1)) d.2).resPrime)

theorem capped (v : Fin t → F.Vertex) (z : Fin l) :
    ∀ w ∈ support F v, (w.val:ℝ) ≤ max U (2*x) := by
  intro w hw
  rcases mem_union.mp hw with h₁ | h₂
  · exact (F.shield z).cap _ h₁
  obtain ⟨⟨d,j⟩,_,rfl⟩ := mem_image.mp h₂
  apply le_max_of_le_right
  refine (q_base _).trans ?_
  exact Sites.cap (c := kind s c) (a := (F.put (v d) j).val)
    e.scale.lower e.ready ((F.put (v d) j).prop.1.symm ▸ j.prop)

theorem short (v : Fin t → F.Vertex) :
    (support F v).card ≤ s.S.card + (t+1) * (⌈a⌉₊ * i) := by
  have hd : Fintype.card e.T ≤ ⌈a⌉₊ * i := by
    rw [Fintype.card_coe]
    exact_mod_cast e.ready.length.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil a) (Nat.cast_nonneg i))
  have he : F.excluded.card ≤ s.S.card + ⌈a⌉₊ * i := by
    have ht := card_exclude (S := s.S) (t := r.old F.rest) (R := ∅)
    rw [card_empty,zero_add] at ht
    exact ht.trans (Nat.add_le_add_left ((Fintype.card_le_of_injective _ r.fixed.injective).trans hd) _)
  refine (card_union_le _ _).trans ((Nat.add_le_add he (card_image_le.trans_eq card_univ)).trans ?_)
  rw [Fintype.card_prod,Fintype.card_fin,add_mul,one_mul,add_comm (t * _),← add_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left t hd) _

/-- One base for both exponential bounds, fixed across stages. -/
def cost (n B t S : ℕ) (a : ℝ) : ℝ :=
  max ((n:ℝ)^⌈a⌉₊ * B) (2 * (1 + S + ((t:ℝ)+1)*⌈a⌉₊))

theorem cost_ge (n B t S : ℕ) (a : ℝ) : 2 ≤ cost n B t S a := by
  apply le_max_of_le_right
  have : (0:ℝ) ≤ ((t:ℝ)+1)*⌈a⌉₊ := by positivity
  linarith [Nat.cast_nonneg (α := ℝ) S]

theorem size_support (v : Fin t → F.Vertex) (hi : i ≠ 0) :
    ((support F v).card:ℝ) ≤ cost n B t s.S.card a ^ i := by
  let w : ℝ := 1 + s.S.card + ((t:ℝ)+1)*⌈a⌉₊
  have hw : 1 ≤ w := by unfold w; exact le_add_of_le_of_nonneg (by simp) (by positivity)
  have h₁ : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  calc
    _ ≤ (s.S.card:ℝ) + ((t:ℝ)+1)*(⌈a⌉₊ * (i:ℝ)) := by exact_mod_cast short F v
    _ ≤ i * w := by
      unfold w
      nlinarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) s.S.card)]
    _ ≤ 2^i * w^i := mul_le_mul (clock_cost i) (le_self_pow₀ hw hi)
      (zero_le_one.trans hw) (by positivity)
    _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (le_max_right _ _) _

structure Entry (L : IntermediateField ℚ ℂ) where
  Y : Type
  [group : Group Y]
  [finite : Fintype Y]
  f : GK L →* Y

attribute [instance] Entry.group Entry.finite

variable (d : Entry L)

abbrev imageMap := ((outgoingMap F).prod d.f).rangeRestrict

theorem order_bound (hi : i ≠ 0) (hb : Nat.card d.Y ≤ B) :
    (Nat.card ((outgoingMap F).prod d.f).range:ℝ) ≤ cost n B t s.S.card a ^ i := by
  have hd : Fintype.card r.Outside ≤ ⌈a⌉₊ * i := by
    exact_mod_cast (e.length r.fixed).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil a) (Nat.cast_nonneg i))
  have hb' : 1 ≤ (B:ℝ) := by exact_mod_cast (Nat.card_pos (α := d.Y)).trans_le hb
  have ht := join_size (outgoingMap F) d.f
  rw [Symbols.size] at ht
  calc
    _ ≤ (n:ℝ)^(Fintype.card r.Outside) * Nat.card d.Y := by exact_mod_cast ht
    _ ≤ (n:ℝ)^(⌈a⌉₊ * i) * (B:ℝ)^i :=
      mul_le_mul (pow_le_pow_right₀ (by exact_mod_cast NeZero.one_le) hd)
        ((show (Nat.card d.Y:ℝ) ≤ B by exact_mod_cast hb).trans (le_self_pow₀ hb' hi))
        (by positivity) (by positivity)
    _ ≤ _ := by rw [pow_mul,← mul_pow]; exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) _

abbrev power (n B : ℕ) := n * B.factorial

instance power_ne (n B : ℕ) [NeZero n] : NeZero (power n B) :=
  ⟨mul_ne_zero (NeZero.ne _) (Nat.factorial_pos B).ne'⟩

theorem image_exp (hb : Nat.card d.Y ≤ B) :
    ∀ y : ((outgoingMap F).prod d.f).range, y ^ power n B = 1 := by
  intro y
  apply Subtype.ext
  change y.val ^ power n B = 1
  refine Prod.ext (orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_of_pow_eq_one (Symbols.exponent y.val.1)).trans (dvd_mul_right n B.factorial))) ?_
  exact orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard y.val.2).trans
    ((Nat.dvd_factorial Nat.card_pos hb).trans (dvd_mul_left _ _)))

theorem image_quiet (z : Fin l) (v : Fin t → F.Vertex) (hf : Quiet d.f (support F v)) :
    Quiet (imageMap F d) (support F v) := by
  let _ := incAlg h
  exact Quiet.join (marked_quiet s.primitive
    (fun w hw => (F.shield z).safe w (fun hw' => hw (mem_union_left _ hw'))) F.good) hf

variable {Z : Type} [Fintype Z] (D : Z → Entry L) (B₀ : Z → ℕ)

def menu : Menu L n := Menu.joint (fun j => imageMap F (D j)) (fun j => power n (B₀ j))

def probe (j : Z) (z : Fin l) (v : Fin t → F.Vertex) (hi : i ≠ 0)
    (hb : Nat.card (D j).Y ≤ B₀ j) (hc : IsLocallyConstant (D j).f)
    (hf : Quiet (D j).f (support F v)) :
    Probe F (menu F D B₀) (power n (B₀ j)) (cost n (B₀ j) t s.S.card a) where
  D := ((outgoingMap F).prod (D j).f).range
  proj := view (fun j => imageMap F (D j)) j
  surj := view_surjective _ _ (MonoidHom.rangeRestrict_surjective _)
  divides := entry_dvd n (fun j => power n (B₀ j)) j
  exponent := image_exp F _ hb
  bound := order_bound F _ hi hb
  onto := MonoidHom.rangeRestrict_surjective ((outgoingMap F).prod (D j).f)
  constant := join_lc (groupMap_lc s.primitive (inc h) F.poles) hc
  R := support F v
  contains := subset_union_left
  quiet := image_quiet F _ z v hf
  size := size_support F v hi
  cap := capped F v z
  restriction := (MonoidHom.fst _ _).comp ((outgoingMap F).prod (D j).f).range.subtype
  reads := rfl

end QAProbe
#print axioms QAProbe.probe
