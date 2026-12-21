import Bridge.ProcyclicSamplingTriple
import Bridge.ProcyclicSamplingUniform
import Bridge.PowerResampleFibre

/-!
# Uniform estimates with arbitrary total weights on retained rows

Apply the existing joint comparison once, to the union of all bad
events. The number of labels can vary with the retained row.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts
open Selmer.Trials Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

open ECPoints.Resample

abbrev counting (X : Type*) [Fintype X] := uniformOn (fun _ : X => True)

theorem counting_total [Nonempty Ω] : total (counting Ω) = 1 :=
  uniform_total _ ⟨Classical.arbitrary Ω,trivial⟩

theorem counting_weight (g : Ω) : (counting Ω).weight g = (Fintype.card Ω : ℚ)⁻¹ := by
  simp [counting,uniformOn,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem counting_mass (P : Ω → Prop) :
    (counting Ω).mass P = (Nat.card {g // P g} : ℚ) / Fintype.card Ω := by
  rw [Law.mass,div_eq_mul_inv,← weighted_card]
  simp only [counting_weight]

variable {D : Type} [Fintype D] {L : D → Type} [∀ d, Fintype (L d)]
    (f : ∀ d, Fibre (L d))

def rowMass {X : Type} [Fintype X] (w : Fibre X) := ∑ ω, w.μ ω

theorem row_nonneg {X : Type} [Fintype X] (w : Fibre X) : 0 ≤ rowMass w :=
  sum_nonneg (fun _ _ => w.pos _)

theorem row_mass {X : Type} [Fintype X] (w : Fibre X) (P : X → Prop) :
    Selmer.Support.mass w.weight (P ∘ Prod.snd) = rowMass w * (counting X).mass P := by
  change Selmer.Support.mass (Resample.product X w.μ) (P ∘ Prod.snd) = _
  rw [Resample.second w.μ w.read,Selmer.Exposure.uniform,total_atoms]
  rw [Selmer.Support.mass,Law.mass,mul_sum]
  apply sum_congr rfl
  intro g _
  unfold rowMass
  rw [counting_weight]
  by_cases hg : P g <;> simp [hg,div_eq_mul_inv]


def oldMass (P : ∀ d, L d → Prop) :=
  Selmer.Support.mass (old f) (fun x => P x.1 ((f x.1).read x.2))

def bill := ∑ d, (f d).cost

def average (b : D → ℚ) := ∑ d, rowMass (f d) * b d

theorem fresh_mass (P : ∀ d, L d → Prop) :
    Selmer.Support.mass (fresh f) (fun x => P x.1 x.2.2) =
      average f (fun d => (counting (L d)).mass (P d)) := by
  unfold Selmer.Support.mass average
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun d _ => row_mass (f d) (P d)

theorem row_cost (P : ∀ d, L d → Prop) :
    oldMass f P ≤ bill f + average f (fun d => (counting (L d)).mass (P d)) := by
  apply sub_le_iff_le_add.mp
  rw [← fresh_mass]
  exact (abs_le.mp (joint f P)).2

theorem row_tail (P : ∀ d, L d → Prop) {t : ℚ} {b : D → ℚ}
    (h : ∀ d, (counting (L d)).mass (P d) * t^2 ≤ b d) :
    oldMass f P * t^2 ≤ bill f * t^2 + average f b := by
  refine (mul_le_mul_of_nonneg_right (row_cost f P) (sq_nonneg t)).trans ?_
  rw [add_mul]
  apply add_le_add le_rfl
  unfold average
  rw [sum_mul]
  exact sum_le_sum fun d _ => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h d) (row_nonneg _)

end ECPoints.Curve.Sampling.Moments.Counts

#print axioms ECPoints.Curve.Sampling.Moments.Counts.counting_total
#print axioms ECPoints.Curve.Sampling.Moments.Counts.counting_mass
#print axioms ECPoints.Curve.Sampling.Moments.Counts.row_mass
#print axioms ECPoints.Curve.Sampling.Moments.Counts.fresh_mass
#print axioms ECPoints.Curve.Sampling.Moments.Counts.row_cost
#print axioms ECPoints.Curve.Sampling.Moments.Counts.row_tail
