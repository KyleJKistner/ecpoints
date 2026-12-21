import Bridge.PowerResampleCollapse
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Forgetting extra labels preserves the row estimate

For a map with all fibres of the same size k, push the old reading
forward, and multiply the center and the per-atom error allowance by k.
The product of that allowance and the size of the label set is unchanged.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt
open Finset
open scoped Classical


open ECPoints.Resample Selmer.Support

/-- Equal-sized fibres of a readout. -/
structure Projection (A B : Type) [Fintype A] [Fintype B] where
  read : A → B
  k : ℕ
  regular : ∀ y, (univ.filter fun x => read x = y).card = k

namespace Projection
variable {A B : Type} [Fintype A] [Fintype B] (q : Projection A B) (r : Fibre A)

theorem size : Fintype.card A = Fintype.card B * q.k := by
  have h : ((univ : Finset A) : Set A).MapsTo q.read (univ : Finset B) :=
    fun _ _ => mem_univ _
  simpa only [card_univ,q.regular,sum_const,nsmul_eq_mul,Nat.cast_id] using card_eq_sum_card_fiberwise h

theorem regroup_at (y : B) :
    atoms r.μ (q.read ∘ r.read) y - (q.k:ℚ) * r.center =
      ∑ x ∈ univ.filter (fun x => q.read x = y), (atoms r.μ r.read x - r.center) := by
  rw [sum_sub_distrib,sum_const,q.regular,nsmul_eq_mul,sum_filter]
  exact congrArg (· - (q.k:ℚ) * r.center)
    (regroup r.μ r.read (fun x => q.read x = y))

theorem rms :
    ∑ y, (atoms r.μ (q.read ∘ r.read) y - (q.k:ℚ)*r.center)^2 ≤
      Fintype.card B * ((q.k:ℚ)*r.δ)^2 := by
  let f := fun x => atoms r.μ r.read x - r.center
  have step (y : B) : (atoms r.μ (q.read ∘ r.read) y - (q.k:ℚ)*r.center)^2 ≤
      q.k * ∑ x ∈ univ.filter (fun x => q.read x = y), f x ^ 2 := by
    rw [regroup_at]
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,q.regular] using
      sum_mul_sq_le_sq_mul_sq (univ.filter fun x => q.read x = y) (fun _ => (1:ℚ)) f
  have h : ((univ : Finset A) : Set A).MapsTo q.read (univ : Finset B) :=
    fun _ _ => mem_univ _
  refine (sum_le_sum (fun y _ => step y)).trans ?_
  rw [← mul_sum,sum_fiberwise_of_maps_to h]
  refine (mul_le_mul_of_nonneg_left r.rms (Nat.cast_nonneg _)).trans_eq ?_
  rw [size q,Nat.cast_mul]
  ring

def project : Fibre B where
  Ω := r.Ω
  μ := r.μ
  pos := r.pos
  read := q.read ∘ r.read
  center := q.k * r.center
  δ := q.k * r.δ
  nonneg := mul_nonneg (Nat.cast_nonneg _) r.nonneg
  rms := q.rms r

theorem cost : (q.project r).cost = r.cost := by
  change Fintype.card B * ((q.k:ℚ) * r.δ) / 2 = Fintype.card A * r.δ / 2
  rw [q.size,Nat.cast_mul,mul_assoc]

theorem total : (q.project r).total = r.total := rfl

end Projection

namespace Projection
variable {D : Type} [Fintype D] {A B : D → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (q : ∀ i, Projection (A i) (B i)) (r : ∀ i, Fibre (A i))

theorem bill_eq (b : D → ℚ) :
    bill (fun i => (q i).project (r i)) b = bill r b := by
  simp only [bill,Fibre.excess,total,cost]

omit [Fintype D] in
theorem old_eq : old (fun i => (q i).project (r i)) = old r := rfl

end Projection

namespace Projection
variable {A B N : Type} [Fintype A] [Fintype B] [Fintype N]

/-- Reindex the labels as desired and drop the second factor. -/
def first (e : A ≃ B × N) : Projection A B where
  read x := (e x).1
  k := Fintype.card N
  regular y := by
    rw [← Fintype.card_subtype]
    apply Fintype.card_congr
    exact {
      toFun x := (e x.val).2
      invFun n := ⟨e.symm (y,n),by simp⟩
      left_inv x := Subtype.ext (e.injective (by
        rw [Equiv.apply_symm_apply]
        exact Prod.ext x.property.symm rfl))
      right_inv n := by simp }

/-- This includes regular quotients of the product of all labels. -/
def quotient [Group A] [Group B] (f : A →* B) (sur : Function.Surjective f) :
    Projection A B where
  read := f
  k := (univ.filter fun x => f x = 1).card
  regular y := by
    obtain ⟨a,rfl⟩ := sur y
    rw [← Fintype.card_subtype,← Fintype.card_subtype]
    apply Fintype.card_congr
    exact {
      toFun x := ⟨a⁻¹ * x.val,by simp [x.property]⟩
      invFun x := ⟨a * x.val,by simp [x.property]⟩
      left_inv x := Subtype.ext (mul_inv_cancel_left _ _)
      right_inv x := Subtype.ext (inv_mul_cancel_left _ _) }

end Projection

namespace Projection
variable {I J A B : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    [Group A] [Group B]

/-- Retain any subset of the old coordinates, in any order, and take
a possibly different quotient in each retained coordinate. -/
def coordinates (i : I → J) (hi : Function.Injective i) (f : I → A →* B)
    (sur : ∀ v, Function.Surjective (f v)) : Projection (J → A) (I → B) := by
  let g : (J → A) →* (I → B) :=
    { toFun := fun x v => f v (x (i v))
      map_one' := funext fun v => map_one (f v)
      map_mul' := fun x y => funext fun v => map_mul (f v) (x (i v)) (y (i v)) }
  refine quotient g ?_
  intro y
  choose a ha using fun v => sur v (y v)
  refine ⟨Function.extend i a (fun _ => 1),?_⟩
  funext v
  change f v (Function.extend i a (fun _ => 1) (i v)) = y v
  rw [hi.extend_apply,ha]

theorem coordinates_read (i : I → J) (hi : Function.Injective i) (f : I → A →* B)
    (sur : ∀ v, Function.Surjective (f v)) (x : J → A) (v : I) :
    (coordinates i hi f sur).read x v = f v (x (i v)) := rfl

end Projection

end ECPoints.Curve.Sampling.Moments.Counts.Tilt

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Projection.size
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Projection.regroup_at
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Projection.rms
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Projection.project
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Projection.cost
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Projection.total

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Projection.bill_eq
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Projection.old_eq
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Projection.first
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Projection.quotient
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Projection.coordinates
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Projection.coordinates_read
