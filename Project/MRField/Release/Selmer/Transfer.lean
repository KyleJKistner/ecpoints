import MRField.Release.Selmer.Arithmetic
import MRField.Release.Selmer.Excision

/-!
# Passing through a zigzag of paired comparisons

The arrows can point in either direction. We neither impose an order
bound on the intervening matrices nor identify the comparison matrices
with a fixed choice of coordinates over the entire old ring.
-/
set_option autoImplicit false
noncomputable section
namespace Selmer.Transfer

open Matrix Comparison Reduction DualNumber TrivSqZeroExt
open scoped Selmer.Pairing
variable {E ι : Type*} [CommRing E] [Fintype ι] [DecidableEq ι]
  {I : Ideal E} {n : ℕ} {M N H : Matrix ι ι E}

def Step (I : Ideal E) (M N : Matrix ι ι E) : Prop :=
  ∃ P Q : Matrix ι ι E, N * P = Q * M ∧
    P.map (Ideal.Quotient.mk I) = 1 ∧ Q.map (Ideal.Quotient.mk I) = 1

abbrev Joined (I : Ideal E) := Relation.EqvGen (Step (ι := ι) I)

theorem step_iff (hI : I ^ n = ⊥) (h : Step I M N)
    (ann : ∀ r ∈ I, ∀ i j, r * H i j = 0) : M = H ↔ N = H := by
  obtain ⟨P,Q,hc,hp,hq⟩ := h
  have diff (Y : Matrix ι ι E) (hy : Y.map (Ideal.Quotient.mk I) = 1) :
      ∀ i j, (Y - 1) i j ∈ I := by
    apply Normalize.zero_mod_iff.mp
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), hy, sub_self]
  have left : Q * H = H := by
    suffices (Q - 1) * H = 0 by rwa [sub_mul, one_mul, sub_eq_zero] at this
    apply Matrix.ext
    intro i j
    exact Finset.sum_eq_zero fun k _ => ann _ (diff Q hq i k) k j
  have right : H * P = H := by
    suffices H * (P - 1) = 0 by rwa [mul_sub, mul_one, sub_eq_zero] at this
    apply Matrix.ext
    intro i j
    exact Finset.sum_eq_zero fun k _ => by rw [mul_comm, ann _ (diff P hp k j)]
  constructor
  · intro hm
    apply (Normalize.unit_of_one_mod hI hp).mul_right_cancel
    rw [hc,hm,left,right]
  · intro hn
    apply (Normalize.unit_of_one_mod hI hq).mul_left_cancel
    rw [← hc,hn,left,right]

theorem joined_iff (hI : I ^ n = ⊥) (h : Joined I M N)
    (ann : ∀ r ∈ I, ∀ i j, r * H i j = 0) : M = H ↔ N = H := by
  induction h with
  | rel _ _ he => exact step_iff hI he ann
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ij => exact ih.trans ij

section Cochains
variable {C₀ C₁ C₂ C₃ : Type*}
  [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂] [AddCommGroup C₃]
  [Module E C₀] [Module E C₁] [Module E C₂] [Module E C₃]
  {d : C₀ →ₗ[E] C₁} {δ : C₁ →ₗ[E] C₂} {g : C₂ →ₗ[E] C₃}
  {C₀' C₁' C₂' C₃' : Type*}
  [AddCommGroup C₀'] [AddCommGroup C₁'] [AddCommGroup C₂'] [AddCommGroup C₃']
  [Module E C₀'] [Module E C₁'] [Module E C₂'] [Module E C₃']
  {d' : C₀' →ₗ[E] C₁'} {δ' : C₁' →ₗ[E] C₂'} {g' : C₂' →ₗ[E] C₃'}
  {T : Contraction d δ g (action M)} {U : Contraction d' δ' g' (action N)}
  {f₁ : C₁ →ₗ[E] C₁'} {f₂ : C₂ →ₗ[E] C₂'}
  [StarRing E] {t : E} {B : Cups δ} {B' : Cups δ'}

theorem arrow (h : Excision.Compatible T U f₁ f₂ I t B B')
    (hm : M.map (Ideal.Quotient.mk I) = 0) : Joined I M N :=
  Relation.EqvGen.rel _ _ ⟨_,_,h.comparison hm⟩
end Cochains

/-- Consume exactly the coordinate equality from Arithmetic.construct. -/
theorem specialize {R : Type*} [CommRing R] [StarRing R] {m : Ideal R[ε]}
    {A B V : Matrix ι ι R[ε]} {Z : Matrix ι ι R}
    (nil : m ^ n = ⊥) (hs : ∀ r ∈ m, star r ∈ m)
    (hv : V.map (Ideal.Quotient.mk m) = 1)
    (eq : Vᴴ * A * V = Pairing.deform 0 Z)
    (ann : ∀ r ∈ m, ∀ i j, r.fst * Z i j = 0) (path : Joined m A B) :
    B = Pairing.deform 0 Z := by
  have h (r) (hr : r ∈ m) (i j) : r * Pairing.deform 0 Z i j = 0 := by
    apply TrivSqZeroExt.ext
    · simp
    · simpa only [DualNumber.snd_mul, Pairing.deform_fst, Pairing.deform_snd,
        Matrix.zero_apply, mul_zero, add_zero, snd_zero] using ann r hr i j
  exact (joined_iff nil path h).mp (Transport.socle nil hs hv eq h)

end Selmer.Transfer

#print axioms Selmer.Transfer.joined_iff
#print axioms Selmer.Transfer.arrow
#print axioms Selmer.Transfer.specialize
