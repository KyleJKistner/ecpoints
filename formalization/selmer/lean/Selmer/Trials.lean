import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive search for the prescribed Frobenius arrays

A point of Ω specifies the entire draw. The history just before a trial
partitions Ω, including all futures. Exceptional histories stop the search
before a draw, repetitions stop it on that draw, and each block uses its
first hit. Trials after this hit in the same block are ignored. All masses
are unnormalised, including the restriction to a selected dimension.

The analytic input is a one-step comparison with the uniform law on a
feasible Frobenius fibre. The arguments below convert it into a uniform
success bound, iterate on live histories and charge the union of discarded
paths only once, even for multiple overlapping searches on the same Ω.
-/

set_option autoImplicit false
noncomputable section
namespace Selmer.Trials
open scoped Classical

/-- Subprobability allows outcomes removed before the search. -/
structure Law (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℚ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x ≤ 1

variable {Ω H I : Type*}

namespace Law
variable [Fintype Ω] (μ : Law Ω)

def mass (A : Ω → Prop) := ∑ x, if A x then μ.weight x else 0

theorem mass_nonneg (A : Ω → Prop) : 0 ≤ μ.mass A := by
  apply Finset.sum_nonneg
  intro x _
  split
  · exact μ.nonneg x
  · exact le_rfl

theorem mass_le_one (A : Ω → Prop) : μ.mass A ≤ 1 := by
  refine le_trans (Finset.sum_le_sum ?_) μ.total
  intro x _
  split
  · exact le_rfl
  · exact μ.nonneg x

theorem mono {A B : Ω → Prop} (h : ∀ x, A x → B x) : μ.mass A ≤ μ.mass B := by
  apply Finset.sum_le_sum
  intro x _
  by_cases ha : A x
  · simp only [if_pos ha, if_pos (h x ha), le_refl]
  · simp only [if_neg ha]
    split
    · exact μ.nonneg x
    · exact le_rfl

theorem union {A B C : Ω → Prop} (h : ∀ x, A x → B x ∨ C x) :
    μ.mass A ≤ μ.mass B + μ.mass C := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hn := μ.nonneg x
  specialize h x
  split_ifs <;> first | linarith | tauto

theorem cover (S : Finset I) {A : Ω → Prop} (B : I → Ω → Prop)
    (h : ∀ x, A x → ∃ i ∈ S, B i x) :
    μ.mass A ≤ ∑ i ∈ S, μ.mass (B i) := by
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have hn : ∀ i ∈ S, (0 : ℚ) ≤ if B i x then μ.weight x else 0 := by
    intro i _
    split
    · exact μ.nonneg x
    · exact le_rfl
  by_cases hx : A x
  · obtain ⟨i, hi, hb⟩ := h x hx
    simpa only [if_pos hx, if_pos hb] using Finset.single_le_sum hn hi
  · rw [if_neg hx]
    exact Finset.sum_nonneg hn

theorem fibres [Fintype H] (obs : Ω → H) (A : Ω → Prop) :
    μ.mass A = ∑ h, μ.mass (fun x => obs x = h ∧ A x) := by
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases ha : A x <;> simp [ha]

theorem complement (A B : Ω → Prop) :
    μ.mass (fun x => A x ∧ ¬B x) = μ.mass A - μ.mass (fun x => A x ∧ B x) := by
  rw [eq_sub_iff_add_eq]
  unfold mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases ha : A x <;> by_cases hb : B x <;> simp [ha, hb]

/-- A bound on whole observation fibres implies contraction of the live
mass. No hypothesis involves the distribution conditioned on what happens
after the current trial. A fibre with no continuing point costs zero. -/
theorem contract [Fintype H] (obs : Ω → H) (A B hit : Ω → Prop)
    {b : ℚ} (hb : b ≤ 1)
    (survives : ∀ x, B x → ¬hit x)
    (known : ∀ x y, B x → obs x = obs y → A y)
    (step : ∀ x, A x → b * μ.mass (fun y => obs y = obs x) ≤
      μ.mass (fun y => obs y = obs x ∧ hit y)) :
    μ.mass B ≤ (1-b) * μ.mass A := by
  rw [μ.fibres obs B, μ.fibres obs A, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro h _
  by_cases hB : ∃ x, obs x = h ∧ B x
  · obtain ⟨x, rfl, hx⟩ := hB
    have hA := μ.mono (A := fun y => obs y = obs x)
      (B := fun y => obs y = obs x ∧ A y)
      (fun y hy => ⟨hy, known x y hx hy.symm⟩)
    refine le_trans (μ.mono (B := fun y => obs y = obs x ∧ ¬hit y)
      (fun y hy => ⟨hy.1, survives y hy.2⟩)) ?_
    rw [μ.complement (fun y => obs y = obs x) hit]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr hb))
    linarith only [step x (known x x hx rfl)]
  · refine le_trans ?_ (mul_nonneg (sub_nonneg.mpr hb) (μ.mass_nonneg _))
    unfold mass
    exact le_of_eq (Finset.sum_eq_zero fun x _ => if_neg fun hx => hB ⟨x, hx⟩)

end Law

/-- The three tests may overlap. Even a hit is unusable on a repetition. -/
structure Trial where
  exceptional : Prop
  repeated : Prop
  hit : Prop

def Trial.clean (t : Trial) := ¬t.exceptional ∧ ¬t.repeated

/-- Both indices are zero-based, with the block index first. -/
structure Search (Ω H : Type*) where
  enter : Ω → Prop
  seen : ℕ → ℕ → Ω → H
  trial : ℕ → ℕ → Ω → Trial

namespace Search
variable (P : Search Ω H)

/-- Only completed observations, initial eligibility and the current
exceptional-history test must be determined before the next exposure. -/
def Adapted (s r : ℕ) : Prop :=
  ∀ i < s, ∀ j < r, ∀ x y, P.seen i j x = P.seen i j y →
    (P.enter x ↔ P.enter y) ∧
    ((P.trial i j x).exceptional ↔ (P.trial i j y).exceptional) ∧
    ∀ a c, (a < i ∧ c < r) ∨ (a = i ∧ c < j) → P.trial a c x = P.trial a c y

def missed (i j : ℕ) (x : Ω) : Prop :=
  ∀ c < j, (P.trial i c x).clean ∧ ¬(P.trial i c x).hit

def chosen (i j : ℕ) (x : Ω) : Prop :=
  P.missed i j x ∧ (P.trial i j x).clean ∧ (P.trial i j x).hit

def found (s r : ℕ) (x : Ω) : Prop := ∀ i < s, ∃ j < r, P.chosen i j x

/-- This is determined by the prefix strictly before trial j. -/
def pending (r i j : ℕ) (x : Ω) : Prop :=
  P.enter x ∧ P.found i r x ∧ P.missed i j x

def interrupted (s r : ℕ) (x : Ω) : Prop :=
  ∃ i < s, ∃ j < r, P.pending r i j x ∧ ¬(P.trial i j x).clean

theorem chosen_unique {x : Ω} {i j k : ℕ} (hj : P.chosen i j x) (hk : P.chosen i k x) :
    j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim ((hk.1 j h).2 hj.2.2)
  · exact h
  · exact False.elim ((hj.1 k h).2 hk.2.2)

/-- Recover a single array of first-hit indices before drawing any switch bits. -/
theorem indices {x : Ω} {s r : ℕ} (h : P.found s r x) :
    ∃ f : Fin s → Fin r, ∀ i, P.chosen i.val (f i).val x := by
  have h' : ∀ i : Fin s, ∃ j : Fin r, P.chosen i.val j.val x := by
    intro i
    obtain ⟨j, hj, hc⟩ := h i.val i.isLt
    exact ⟨⟨j, hj⟩, hc⟩
  exact Classical.axiomOfChoice h'

/-- A failed, uninterrupted search exhausts a block it actually reached. -/
theorem exhaust {s r : ℕ} {x : Ω} (he : P.enter x) (hf : ¬P.found s r x)
    (ok : ¬P.interrupted s r x) :
    ∃ i < s, P.pending r i r x := by
  have bad : ∃ i, i < s ∧ ¬∃ j < r, P.chosen i j x := by
    by_contra h
    exact hf (fun i hi => by by_contra hn; exact h ⟨i, hi, hn⟩)
  let i := Nat.find bad
  obtain ⟨hi, fail⟩ := Nat.find_spec bad
  have reached : P.found i r x := by
    intro a ha
    by_contra hn
    exact Nat.find_min bad ha ⟨lt_trans ha hi, hn⟩
  refine ⟨i, hi, he, reached, ?_⟩
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have prev : P.missed i j x := fun c hc => ih c hc (lt_trans hc hj)
    have clean : (P.trial i j x).clean := by
      by_contra hn
      exact ok ⟨i, hi, j, hj, ⟨he, reached, prev⟩, hn⟩
    exact ⟨clean, fun hit => fail ⟨j, hj, prev, clean, hit⟩⟩

theorem pending_known {s r i j : ℕ} (adapt : P.Adapted s r) (hi : i < s) (hj : j < r)
    {x y : Ω} (hx : P.pending r i j x) (hxy : P.seen i j x = P.seen i j y) :
    P.pending r i j y := by
  obtain ⟨he, _, past⟩ := adapt i hi j hj x y hxy
  refine ⟨he.mp hx.1, ?_, ?_⟩
  · intro a ha
    obtain ⟨c, hc, prev, clean, hit⟩ := hx.2.1 a ha
    refine ⟨c, hc, ?_⟩
    unfold chosen
    rw [← past a c (.inl ⟨ha, hc⟩)]
    refine ⟨?_, clean, hit⟩
    intro k hk
    rw [← past a k (.inl ⟨ha, lt_trans hk hc⟩)]
    exact prev k hk
  · intro c hc
    rw [← past i c (.inr ⟨rfl, hc⟩)]
    exact hx.2.2 c hc

variable [Fintype Ω] (μ : Law Ω)

/-- No division by the mass of a history is needed. Both sides refer to
the *whole* history fibre, before removing repetitions or other futures. -/
def Lower (s r : ℕ) (b : ℚ) : Prop :=
  ∀ i < s, ∀ j < r, ∀ x, P.pending r i j x → ¬(P.trial i j x).exceptional →
    b * μ.mass (fun y => P.seen i j y = P.seen i j x) ≤
      μ.mass (fun y => P.seen i j y = P.seen i j x ∧ (P.trial i j y).hit)

variable [Fintype H] {s r : ℕ} {b : ℚ}

/-- The probability of reaching a block and remaining live through j
misses decays geometrically, even if each test uses the preceding choices. -/
theorem block (adapt : P.Adapted s r) (step : P.Lower μ s r b) (hb : b ≤ 1)
    {i : ℕ} (hi : i < s) (j : ℕ) (hj : j ≤ r) :
    μ.mass (P.pending r i j) ≤ (1-b)^j * μ.mass P.enter := by
  induction j with
  | zero =>
    rw [pow_zero, one_mul]
    exact μ.mono (fun _ hx => hx.1)
  | succ j ih =>
    have hlt : j < r := hj
    have old : ∀ x, P.pending r i (j+1) x → P.pending r i j x :=
      fun _ hx => ⟨hx.1, hx.2.1, fun c hc => hx.2.2 c (Nat.lt_succ_of_lt hc)⟩
    have last : ∀ x, P.pending r i (j+1) x →
        (P.trial i j x).clean ∧ ¬(P.trial i j x).hit :=
      fun _ hx => hx.2.2 j (Nat.lt_succ_self j)
    rw [pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hlt.le) (sub_nonneg.mpr hb))
    let active := fun x => P.pending r i j x ∧ ¬(P.trial i j x).exceptional
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (μ.mono (A := active) (fun _ hx => hx.1)) (sub_nonneg.mpr hb))
    refine μ.contract (P.seen i j) active _ (fun x => (P.trial i j x).hit) hb
      (fun x hx => (last x hx).2) ?_ (fun x hx => step i hi j hlt x hx.1 hx.2)
    intro x y hx he
    exact ⟨P.pending_known adapt hi hlt (old x hx) he,
      fun bad => (last x hx).1.1 ((adapt i hi j hlt x y he).2.1.mpr bad)⟩

/-- Loss from exhaustion alone, restricted to the desired starting data. -/
theorem exhaustion_bound (adapt : P.Adapted s r) (step : P.Lower μ s r b) (hb : b ≤ 1) :
    μ.mass (fun x => P.enter x ∧ ¬P.found s r x ∧ ¬P.interrupted s r x) ≤
      s * (1-b)^r * μ.mass P.enter := by
  refine le_trans (μ.cover (Finset.range s) (fun i => P.pending r i r) ?_) ?_
  · intro x hx
    obtain ⟨i, hi, hp⟩ := P.exhaust hx.1 hx.2.1 hx.2.2
    exact ⟨i, Finset.mem_range.mpr hi, hp⟩
  · calc
      _ ≤ ∑ _i ∈ Finset.range s, (1-b)^r * μ.mass P.enter :=
        Finset.sum_le_sum (fun _ hi =>
          P.block μ adapt step hb (Finset.mem_range.mp hi) r le_rfl)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- The discarded set may include missing intervals and any other initial
losses. On eligible paths it must contain the exceptional and repeated
draws encountered before stopping. It need not be observable in advance. -/
def Covers (s r : ℕ) (target discard : Ω → Prop) : Prop :=
  ∀ x, target x → ¬discard x → P.enter x ∧ ¬P.interrupted s r x

/-- This also charges any discarded paths on which all blocks succeeded. -/
theorem loss (adapt : P.Adapted s r) (step : P.Lower μ s r b) (hb : b ≤ 1)
    {target discard : Ω → Prop} (covers : P.Covers s r target discard) :
    μ.mass (fun x => discard x ∨ (target x ∧ ¬P.found s r x)) ≤
      μ.mass discard + s * (1-b)^r := by
  refine le_trans (μ.union (B := discard)
    (C := fun x => P.enter x ∧ ¬P.found s r x ∧ ¬P.interrupted s r x) ?_)
    (add_le_add le_rfl ((P.exhaustion_bound μ adapt step hb).trans ?_))
  · intro x hx
    by_cases hd : discard x
    · exact .inl hd
    have hx := hx.resolve_left hd
    obtain ⟨he, ok⟩ := covers x hx.1 hd
    exact .inr ⟨he, hx.2, ok⟩
  · exact mul_le_of_le_one_right
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hb) _)) (μ.mass_le_one _)

theorem failure (adapt : P.Adapted s r) (step : P.Lower μ s r b) (hb : b ≤ 1)
    {target discard : Ω → Prop} (covers : P.Covers s r target discard) :
    μ.mass (fun x => target x ∧ ¬P.found s r x) ≤
      μ.mass discard + s * (1-b)^r := by
  exact (μ.mono (fun _ hx => Or.inr hx)).trans (P.loss μ adapt step hb covers)

/-- The union of all interrupted histories can itself be used as the
discarded set without a separate probability bound at each trial. -/
theorem stopped_failure (adapt : P.Adapted s r) (step : P.Lower μ s r b) (hb : b ≤ 1) :
    μ.mass (fun x => P.enter x ∧ ¬P.found s r x) ≤
      μ.mass (P.interrupted s r) + s * (1-b)^r :=
  P.failure μ adapt step hb (fun _ he hn => ⟨he, hn⟩)

end Search

/-- An indicator estimate with error at most half the least guaranteed
density. The ideal probability can vary from one history to the next. -/
def Comparison (D : ℕ) (history accepted : ℚ) : Prop :=
  ∃ p : ℚ, 1 / (D : ℚ) ≤ p ∧
    |accepted - p * history| ≤ (1 / (2 * (D : ℚ))) * history

namespace Comparison

/-- In the compositum, the two restrictions together are injective.
On a prescribed Kummer fibre only the restriction to M varies. Its
degree bounds the denominator even with further width conditions.
The indicator comparison itself is the external arithmetic input. -/
theorem of_fibre {G M K : Type*} [Fintype M]
    {D : ℕ} {history accepted : ℚ} (π : G → M) (κ : G → K)
    (joint : Function.Injective (fun g => (π g, κ g))) (degree : Fintype.card M ≤ D)
    (F : Finset G) (v : K) (fixed : ∀ g ∈ F, κ g = v)
    (test : M → Prop) (possible : ∃ g ∈ F, test (π g))
    (estimate : |accepted - (((F.filter (fun g => test (π g))).card : ℚ) / F.card) *
        history| ≤ (1 / (2 * (D : ℚ))) * history) :
    Comparison D history accepted := by
  have bound : F.card ≤ D := by
    refine le_trans ?_ degree
    rw [← Finset.card_univ]
    exact Finset.card_le_card_of_injOn π (fun _ _ => Finset.mem_univ _)
      (fun x hx y hy he => joint (Prod.ext he ((fixed x hx).trans (fixed y hy).symm)))
  obtain ⟨g, hg, ht⟩ := possible
  have pos : 0 < F.card := Finset.card_pos.mpr ⟨g, hg⟩
  have good : 1 ≤ (F.filter (fun z => test (π z))).card :=
    Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg, ht⟩⟩
  refine ⟨_, ?_, estimate⟩
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (pos.trans_le bound)) (Nat.cast_pos.mpr pos),
    one_mul, mul_comm]
  exact (Nat.cast_le.mpr bound).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr good))

/-- Interface for a conditional sampling law. The mass identity can come
from resampling a single mark. The ideal lower bound can also come from
uniform projection in a larger group with a nontrivial joint kernel. -/
theorem of_conditional {D : ℕ} {history accepted actual ideal error : ℚ}
    (hm : 0 ≤ history) (identity : accepted = history * actual)
    (possible : 1 / (D : ℚ) ≤ ideal) (estimate : |actual - ideal| ≤ error)
    (small : error ≤ 1 / (2 * (D : ℚ))) :
    Comparison D history accepted := by
  refine ⟨ideal, possible, ?_⟩
  obtain ⟨lo, hi⟩ := abs_le.mp (estimate.trans small)
  rw [identity, mul_comm history, ← sub_mul, abs_le]
  exact ⟨by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right lo hm,
    mul_le_mul_of_nonneg_right hi hm⟩

/-- The factor 1/(2D) follows from counting and the error tolerance. -/
theorem lower {D : ℕ} {history accepted : ℚ} (h : Comparison D history accepted)
    (hm : 0 ≤ history) : (1 / (2 * (D : ℚ))) * history ≤ accepted := by
  obtain ⟨p, hp, he⟩ := h
  have hq : (1 : ℚ) / (2 * D) ≤ p / 2 := by
    rw [mul_comm, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hp (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right hq hm, (abs_le.mp he).1]

end Comparison

theorem rate_le_one {D : ℕ} (hd : 0 < D) : (1 : ℚ) / (2 * D) ≤ 1 := by
  have hD : (1 : ℚ) ≤ D := Nat.one_le_cast.mpr hd
  rw [div_le_iff₀ (by linarith : (0 : ℚ) < 2 * D)]
  linarith

namespace Search
variable (P : Search Ω H) [Fintype Ω] (μ : Law Ω) {s r D : ℕ}

/-- A comparison on every eligible history. Repetitions have indicator
zero as in the sampling lemma, but their mass remains in the denominator. -/
def Sampling (s r D : ℕ) : Prop :=
  ∀ i < s, ∀ j < r, ∀ x, P.pending r i j x → ¬(P.trial i j x).exceptional →
    Comparison D (μ.mass (fun y => P.seen i j y = P.seen i j x))
      (μ.mass (fun y => P.seen i j y = P.seen i j x ∧
        (P.trial i j y).hit ∧ ¬(P.trial i j y).repeated))

theorem lower_of_sampling (sample : P.Sampling μ s r D) :
    P.Lower μ s r (1 / (2 * (D : ℚ))) := by
  intro i hi j hj x hx ok
  exact ((sample i hi j hj x hx ok).lower (μ.mass_nonneg _)).trans
    (μ.mono (fun _ hy => ⟨hy.1, hy.2.1⟩))

theorem chebotarev_failure [Fintype H] (hd : 0 < D) (adapt : P.Adapted s r)
    (sample : P.Sampling μ s r D)
    {target discard : Ω → Prop} (covers : P.Covers s r target discard) :
    μ.mass (fun x => target x ∧ ¬P.found s r x) ≤
      μ.mass discard + s * (1 - 1 / (2 * (D : ℚ)))^r :=
  P.failure μ adapt (P.lower_of_sampling μ sample) (rate_le_one hd) covers

end Search

/-- All required characters can use the same sample, overlapping arbitrarily.
Only the ordinary block-failure terms are summed over characters. -/
theorem simultaneous [Fintype Ω] [Fintype H] [Fintype I] (μ : Law Ω)
    (P : I → Search Ω H) (s r D : I → ℕ) (hd : ∀ k, 0 < D k)
    (adapt : ∀ k, (P k).Adapted (s k) (r k))
    (sample : ∀ k, (P k).Sampling μ (s k) (r k) (D k))
    {target discard : Ω → Prop} (covers : ∀ k, (P k).Covers (s k) (r k) target discard) :
    μ.mass (fun x => discard x ∨ (target x ∧ ¬∀ k, (P k).found (s k) (r k) x)) ≤
      μ.mass discard + ∑ k, s k * (1 - 1 / (2 * (D k : ℚ)))^(r k) := by
  let fail := fun k x => (P k).enter x ∧ ¬(P k).found (s k) (r k) x ∧
    ¬(P k).interrupted (s k) (r k) x
  refine le_trans (μ.union (B := discard) (C := fun x => ∃ k, fail k x) ?_)
    (add_le_add le_rfl (le_trans (μ.cover Finset.univ fail ?_) ?_))
  · intro x hx
    by_cases h : discard x
    · exact .inl h
    have hx := hx.resolve_left h
    obtain ⟨k, hk⟩ := not_forall.mp hx.2
    obtain ⟨he, ok⟩ := covers k x hx.1 h
    exact .inr ⟨k, he, hk, ok⟩
  · rintro x ⟨k, hk⟩
    exact ⟨k, Finset.mem_univ _, hk⟩
  · apply Finset.sum_le_sum
    intro k _
    have hb := rate_le_one (hd k)
    refine ((P k).exhaustion_bound μ (adapt k)
      ((P k).lower_of_sampling μ (sample k)) hb).trans ?_
    exact mul_le_of_le_one_right
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hb) _)) (μ.mass_le_one _)

/-- A finite way to choose r before taking any limit. Every 2D trials
halve the surviving mass, uniformly in the number of trials still unused. -/
theorem dyadic {D : ℕ} (hd : 0 < D) (k : ℕ) :
    (1 - 1 / (2 * (D : ℚ)))^(2 * D * k) ≤ (1 / 2 : ℚ)^k := by
  let b := (1 : ℚ) / (2 * D)
  have bh : b ≤ 1 := rate_le_one hd
  have hd' : (0 : ℚ) < 2 * D := mul_pos (by norm_num) (Nat.cast_pos.mpr hd)
  have aux (r : ℕ) : (1-b)^r * (1+b*r) ≤ 1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, mul_assoc, Nat.cast_succ]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr bh) r)) ih
      have pos := mul_nonneg (mul_self_nonneg b)
        (add_nonneg (Nat.cast_nonneg (α := ℚ) r) zero_le_one)
      linarith only [pos]
  have h := aux (2 * D)
  rw [Nat.cast_mul, Nat.cast_ofNat, show b * (2 * D) = 1 from one_div_mul_cancel hd'.ne'] at h
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr bh) _)
    (by change (1-b)^(2 * D) ≤ 1 / 2; linarith only [h]) _

universe u v

/-- Choose the trial count before specifying any sampling space, initial
data, adaptive tests or exceptional sets. D must be independent of r. -/
theorem uniform_trials (s : ℕ) {D : ℕ} (hd : 0 < D) {ε : ℚ} (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ {Ω : Type u} {H : Type v} [Fintype Ω] [Fintype H]
      (μ : Law Ω) (P : Search Ω H) (target discard : Ω → Prop),
      P.Adapted s r → P.Sampling μ s r D → P.Covers s r target discard →
      μ.mass (fun x => discard x ∨ (target x ∧ ¬P.found s r x)) < μ.mass discard + ε := by
  let q := (s : ℚ) / ε
  let k := q.num.natAbs
  have hk : (k : ℚ) < 2 ^ k := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_lt (α := ℚ)).mpr (Nat.lt_two_pow_self (n := k))
  have hq : q < 2 ^ k := by
    have hn : (q.num : ℚ) ≤ k := by
      rw [← Int.cast_natCast]
      exact Int.cast_le.mpr Int.le_natAbs
    conv_lhs => rw [← q.num_div_den]
    apply (div_lt_iff₀ (Nat.cast_pos.mpr q.den_pos)).mpr
    exact (hn.trans_lt hk).trans_le (le_mul_of_one_le_right
      (pow_nonneg (by norm_num) _) (Nat.one_le_cast.mpr q.den_pos))
  refine ⟨2 * D * k, ?_⟩
  intro r hr Ω H _ _ μ P target discard adapt sample covers
  refine (P.loss μ adapt (P.lower_of_sampling μ sample) (rate_le_one hd) covers).trans_lt
    (add_lt_add_left ?_ _)
  have h₀ : 0 ≤ (1 : ℚ) / (2 * D) :=
    div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hpow := (pow_le_pow_of_le_one (sub_nonneg.mpr (rate_le_one hd))
    (sub_le_self _ h₀) hr).trans (dyadic hd k)
  refine (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg s)).trans_lt ?_
  rw [one_div_pow, ← mul_div_assoc, mul_one, div_lt_iff₀ (pow_pos (by norm_num : (0:ℚ) < 2) k),
    mul_comm ε]
  exact (div_lt_iff₀ hε).mp hq

end Selmer.Trials

#print axioms Selmer.Trials.Law.contract
#print axioms Selmer.Trials.Search.indices
#print axioms Selmer.Trials.Search.block
#print axioms Selmer.Trials.Search.loss
#print axioms Selmer.Trials.Search.stopped_failure
#print axioms Selmer.Trials.Comparison.of_fibre
#print axioms Selmer.Trials.Comparison.of_conditional
#print axioms Selmer.Trials.Search.chebotarev_failure
#print axioms Selmer.Trials.simultaneous
#print axioms Selmer.Trials.dyadic
#print axioms Selmer.Trials.uniform_trials
