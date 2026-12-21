import Bridge.PrimeJoinedStep

/-!
# Degree-one coefficients over the previous ring

Removing the dual-number variable from the comparison leaves two
residually identity matrices over the old ring. In particular every
leading homogeneous piece is independent of the choices.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
namespace ECPoints.Global.Prime.Excision.Joined
open Selmer Matrix DualNumber TrivSqZeroExt ProjectiveTables
open scoped Selmer.Pairing

variable {R k d : Type*} [CommRing R] [Field k] [Fintype d] [DecidableEq d]
  {ρ : R →+* k} {A P : Matrix d d R[ε]} {Z : Matrix d d R} {n l : ℕ}

abbrev constant (M : Matrix d d R[ε]) := M.map (fstHom R R R).toRingHom

abbrev slope (M : Matrix d d R[ε]) := M.map (fun x => x.snd)

omit [Fintype d] [DecidableEq d] in
private theorem decompose (M : Matrix d d R[ε]) :
    M = Pairing.deform (constant M) (slope M) := by
  ext i j <;> rfl

omit [Fintype d] in
private theorem projected (h : P.map (Ideal.Quotient.mk (JetRing.m ρ)) = 1) :
    (constant P).map (Ideal.Quotient.mk (RingHom.ker ρ)) = 1 := by
  have hz : (P-1).map (Ideal.Quotient.mk (JetRing.m ρ)) = 0 := by
    rw [Matrix.map_sub _ (map_sub _),Matrix.map_one _ (map_zero _) (map_one _),h,sub_self]
  have h' : (constant (P-1)).map (Ideal.Quotient.mk (RingHom.ker ρ)) = 0 :=
    Normalize.zero_mod_iff.mpr fun i j => (JetRing.mem _ _).mp (Normalize.zero_mod_iff.mp hz i j)
  unfold constant at h' ⊢
  rw [Matrix.map_sub _ (map_sub _),Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_sub _ (map_sub _),Matrix.map_one _ (map_zero _) (map_one _)] at h'
  exact sub_eq_zero.mp h'

theorem comparison (nil : RingHom.ker ρ ^ (n+1) = ⊥)
    (h : Transfer.Joined (JetRing.m ρ) A (Pairing.deform 0 Z)) :
    constant A = 0 ∧ Transfer.Step (RingHom.ker ρ) Z (slope A) := by
  obtain ⟨P,Q,e,hp,hq⟩ := collapse (JetRing.nilpotent nil) (Relation.EqvGen.symm _ _ h)
  have u := Normalize.unit_of_one_mod nil (projected hp)
  rw [decompose A,decompose P,decompose Q,Pairing.deform_mul,Pairing.deform_mul,
    Pairing.deform_inj] at e
  have h₀ : constant A = 0 := u.mul_right_cancel ((e.1.trans (mul_zero _)).trans
    (zero_mul _).symm)
  refine ⟨h₀,_,_,?_,projected hp,projected hq⟩
  simpa only [h₀,zero_mul,mul_zero,zero_add,add_zero] using e.2

theorem first_nonzero (nil : RingHom.ker ρ ^ (n+1) = ⊥)
    (h : Transfer.Joined (JetRing.m ρ) A (Pairing.deform 0 Z))
    (order : ∀ i j, Z i j ∈ RingHom.ker ρ ^ l) :
    ∀ i j, (A i j).snd - Z i j ∈ RingHom.ker ρ ^ (l+1) :=
  leading (comparison nil h).2 order

theorem other_order (nil : RingHom.ker ρ ^ (n+1) = ⊥)
    (h : Transfer.Joined (JetRing.m ρ) A (Pairing.deform 0 Z))
    (order : ∀ i j, (A i j).snd ∈ RingHom.ker ρ ^ l) :
    ∀ i j, Z i j - (A i j).snd ∈ RingHom.ker ρ ^ (l+1) :=
  leading (reverse_step nil (comparison nil h).2) order

end ECPoints.Global.Prime.Excision.Joined
#print axioms ECPoints.Global.Prime.Excision.Joined.comparison
#print axioms ECPoints.Global.Prime.Excision.Joined.first_nonzero
#print axioms ECPoints.Global.Prime.Excision.Joined.other_order
