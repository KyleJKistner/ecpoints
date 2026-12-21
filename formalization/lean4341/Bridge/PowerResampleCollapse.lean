import Bridge.PowerResampleRow

/-!
# Eliminating the old row variable after uniform replacement

The domain of the replacement law has one term per label vector.
Its mass may come from any upper envelope for each whole row, with
a one-sided error when the envelope is too small.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

namespace ECPoints.Resample
open Selmer.Support
open scoped Classical

variable {D : Type} [Fintype D] {L : D → Type} [∀ d, Fintype (L d)]
  (r : ∀ d, Fibre (L d)) (b : D → ℚ)

def flatWeight (x : Σ d, L d) := even (L x.1) (b x.1) x.2

def bill := ∑ d, ((r d).excess (b d) + (r d).cost)

theorem collapse [∀ d, Nonempty (L d)] (P : ∀ d, L d → Prop) :
    mass (old r) (fun x => P x.1 ((r x.1).read x.2)) ≤
      mass (flatWeight (L := L) b) (fun x => P x.1 x.2) + bill r b := by
  rw [mass,mass,Fintype.sum_sigma,Fintype.sum_sigma,bill,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => (r d).upper (b d) (P d)

theorem bill_le {e : D → ℚ} (hb : ∀ d, (r d).total ≤ b d + e d)
    (hn : ∀ d, 0 ≤ e d) :
    bill r b ≤ ∑ d, (e d + (r d).cost) :=
  Finset.sum_le_sum fun d _ => add_le_add_left
    (max_le (sub_le_iff_le_add'.mpr (hb d)) (hn d)) _

variable {B : Type} [Fintype B] {e : Before r → B} {ν : B → ℚ}

theorem charge (keep : Fits (old r) e ν) (P : Before r → Prop) (R : B → Prop)
    (h : ∀ x, P x → R (e x)) : mass (old r) P ≤ mass ν R :=
  (mass_inclusion (Q := R ∘ e) (fun x => (r x.1).pos _) h).trans (keep.lower R)

theorem outside [∀ d, Nonempty (L d)] (keep : Fits (old r) e ν) (P R : B → Prop)
    (Q : ∀ d, L d → Prop)
    (ok : ∀ x, P (e x) → ¬R (e x) → Q x.1 ((r x.1).read x.2)) :
    mass ν P ≤ mass (flatWeight (L := L) b) (fun x => Q x.1 x.2)
      + mass ν R + ((∑ x, ν x) - ∑ x, old r x) + bill r b := by
  have h : mass (old r) (P ∘ e) ≤
      mass (old r) (fun x => Q x.1 ((r x.1).read x.2)) + mass (old r) (R ∘ e) := by
    rw [mass,mass,mass,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hn : 0 ≤ old r x := (r x.1).pos _
    simp only [Function.comp_apply]
    split_ifs <;> first | linarith | grind
  linarith only [h,keep.lower R,keep.bound P,collapse r b Q]

end ECPoints.Resample

#print axioms ECPoints.Resample.outside
