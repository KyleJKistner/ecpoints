import Bridge.PowerCounts

/-!
# Exposure trees on finite samples

Partition each current sample into up, down and inactive outcomes before
discarding any later failures. An arbitrary refinement of the history at
fixed rank is allowed between steps.
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Drift
open Selmer.Drift
open scoped Classical

variable {Ω : Type*} (r : Ω → ℕ) (good : Ω → Prop)

inductive Exposure : List ℚ → ℕ → Finset Ω → Prop where
  | finish {S : Finset Ω} {h : ℕ} (endpoints : ∀ x ∈ S, good x ∧ r x = h) :
      Exposure [] h S
  | drop {S : Finset Ω} {t : List ℚ} {h : ℕ} (out : ∀ x ∈ S, ¬ good x) :
      Exposure t h S
  | mix {t : List ℚ} {h : ℕ} {s u : Finset Ω} (dis : Disjoint s u)
      (left : Exposure t h s) (right : Exposure t h u) :
      Exposure t h (s.disjUnion u dis)
  | step {t : List ℚ} {f : ℚ} {h : ℕ} {u d z : Finset Ω} (dis : Disjoint u d)
      (rest : Disjoint (u.disjUnion d dis) z)
      (lo : f ≤ share (u.disjUnion d dis) z) (hi : share (u.disjUnion d dis) z ≤ 25/16 * f)
      (test : 2 ≤ h → share u d ≤ 1/8)
      (up : Exposure t (h+1) u) (down : Exposure t (h-1) d) (stay : Exposure t h z) :
      Exposure (f :: t) h ((u.disjUnion d dis).disjUnion z rest)

def high (n : ℕ) (x : Ω) := good x ∧ n ≤ r x

variable {r good} {t : List ℚ} {h : ℕ} {S : Finset Ω}

theorem Exposure.tail (tree : Exposure r good t h S) (n : ℕ) :
    Tail n t h (rate S (high r good n)) := by
  induction tree with
  | @finish s a ha =>
    by_cases he : s = ∅
    · rw [he, rate_empty]; exact .discard _ _
    have hn := mt (mass_zero s).mp he
    rw [show rate s (high r good n) = (if n ≤ a then 1 else 0) from ?_]
    · exact .finish _
    unfold rate
    by_cases le : n ≤ a
    · have eq : s.filter (high r good n) = s :=
        Finset.filter_true_of_mem fun x hx =>
          ⟨(ha x hx).1,(ha x hx).2.symm ▸ le⟩
      rw [eq,div_self hn,ite_eq_left le]
    · have eq : s.filter (high r good n) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        exact fun x hx he => le (he.2.trans_eq (ha x hx).2)
      rw [eq,ite_eq_right le]
      simp [mass]
  | @drop s t h out =>
    have eq : s.filter (high r good n) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun x hx he => out x hx he.1
    rw [rate,eq,(mass_zero _).mpr rfl,zero_div]
    exact .discard _ _
  | @mix t h s u dis _ _ ih₁ ih₂ =>
    rw [rate_union s u dis]
    exact .mix (share_bounds s u).1 (share_bounds s u).2 ih₁ ih₂
  | @step t f h u d z dis rest lo hi test _ _ _ ihu ihd ihz =>
    rw [rate_union _ _ rest,rate_union u d dis]
    have b := share_bounds (u.disjUnion d dis) z
    have c := share_bounds u d
    exact .step lo hi b.1 b.2 c.1 c.2 test ihu ihd ihz

end ECPoints.Drift
#print axioms ECPoints.Drift.Exposure.tail
