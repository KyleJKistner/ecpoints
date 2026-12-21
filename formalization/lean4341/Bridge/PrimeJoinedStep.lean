import Bridge.PrimeJoined

/-!
# Reading the actual comparison on the first variation

A path of comparisons over a nilpotent coefficient ring collapses
to one change of coordinates in each degree. For matrices having
zero constant term, these are honest comparisons of the coefficient
matrices over the old ring.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000

namespace ECPoints.Global.Prime.Excision.Joined
open Selmer Matrix DualNumber TrivSqZeroExt ProjectiveTables
open scoped Selmer.Pairing

section Fold
variable {R d : Type*} [CommRing R] [Fintype d] [DecidableEq d]
  {I : Ideal R} {n : ℕ} {A B C P : Matrix d d R}

private theorem inverse_one (u : IsUnit P)
    (hp : P.map (Ideal.Quotient.mk I) = 1) :
    (Normalize.inverse u).map (Ideal.Quotient.mk I) = 1 := by
  have h := congrArg (fun M : Matrix d d R => M.map (Ideal.Quotient.mk I))
    (Normalize.inverse_mul u)
  rwa [Matrix.map_mul,hp,mul_one,Matrix.map_one _ (map_zero _) (map_one _)] at h

theorem reverse_step (hn : I^n = ⊥) (h : Transfer.Step I A B) :
    Transfer.Step I B A := by
  obtain ⟨P,Q,e,hp,hq⟩ := h
  have u := Normalize.unit_of_one_mod hn hp
  have v := Normalize.unit_of_one_mod hn hq
  refine ⟨_,_,?_,inverse_one u hp,inverse_one v hq⟩
  apply u.mul_right_cancel
  rw [mul_assoc,Normalize.inverse_mul,mul_one,mul_assoc,e,← mul_assoc,Normalize.inverse_mul,one_mul]

theorem chain_step (h : Transfer.Step I A B) (g : Transfer.Step I B C) :
    Transfer.Step I A C := by
  obtain ⟨P,Q,e,hp,hq⟩ := h
  obtain ⟨X,Y,f,hx,hy⟩ := g
  refine ⟨X*P,Y*Q,?_,by rw [Matrix.map_mul,hx,hp,mul_one],
    by rw [Matrix.map_mul,hy,hq,mul_one]⟩
  rw [← mul_assoc,f,mul_assoc,e,mul_assoc]

theorem collapse (hn : I^n = ⊥) (h : Transfer.Joined I A B) :
    Transfer.Step I A B := by
  have h1 : (1 : Matrix d d R).map (Ideal.Quotient.mk I) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  induction h with
  | rel _ _ g => exact g
  | refl _ => exact ⟨1,1,by rw [mul_one,one_mul],h1,h1⟩
  | symm _ _ _ ih => exact reverse_step hn ih
  | trans _ _ _ _ _ ih ij => exact chain_step ih ij

theorem leading {l : ℕ} (h : Transfer.Step I A B) (high : ∀ i j, A i j ∈ I ^ l) :
    ∀ i j, B i j - A i j ∈ I ^ (l+1) := by
  obtain ⟨P,Q,e,hp,hq⟩ := h
  have he := Normalize.leading_eq e hp hq (Normalize.zero_mod_iff.mpr high)
  have hz : (B-A).map (Ideal.Quotient.mk (I ^ (l+1))) = 0 := by
    rw [Matrix.map_sub _ (map_sub _),he,sub_self]
  exact Normalize.zero_mod_iff.mp hz

end Fold
end ECPoints.Global.Prime.Excision.Joined
#print axioms ECPoints.Global.Prime.Excision.Joined.collapse
#print axioms ECPoints.Global.Prime.Excision.Joined.leading
