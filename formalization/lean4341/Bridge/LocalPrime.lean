import Bridge.LocalGrade
import Bridge.LocalQuaternion

/-!
# The irreducible local plane at the coefficient prime

A two-dimensional irreducible mod-p action of an open subgroup of
the absolute Galois group of ℚ_p, with open kernel and p odd, has
order prime to p. We use the shear theorem to reduce to a full image
and exclude it by an explicit second commutator and the graded action.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
namespace ECPoints.Local.Euler
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.LocalCoh
open Representation Function Module IntermediateField
open Selmer Selmer.Scalar ResidualImage

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]
local notation "k" => ZMod p

section OpenKernel
variable [TopologicalSpace G] (b : FieldBase p p G)

include b in
theorem not_full_at_p (two : (2 : k) ≠ 0) (ρ : G →* Plane k)
    (ho : IsOpen (ρ.ker : Set G)) : ¬ Full ρ := by
  intro h
  have odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by
    intro he
    apply two
    have hz := CharP.cast_eq_zero k p
    exact (congrArg (Nat.cast : ℕ → k) he).symm.trans hz)
  obtain ⟨r,i,j,hs⟩ := prime_word ρ h two
  let s := Scalar.comm (Scalar.comm r i) (Scalar.comm r j)
  have h2 : s*s ∈ ρ.ker := by
    rw [MonoidHom.mem_ker,map_mul]
    apply LinearEquiv.ext
    intro v
    rw [LinearEquiv.mul_apply]
    change ρ s (ρ s v) = v
    exact (hs _).trans ((congrArg Neg.neg (hs v)).trans (neg_neg v))
  have hm : ρ s = 1 := MonoidHom.mem_ker.mp (second_square b odd ρ.ker ho r i r j h2)
  have he : (1 : k) = -1 := by
    have hx : ρ s (1,0) = -((1,0) : k × k) := hs _
    rw [hm] at hx
    exact congrArg Prod.fst hx
  exact two (by linear_combination he)

variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V] {μ : Representation (ZMod p) G V}

include b in
theorem frame_prime_to_p (two : (2 : k) ≠ 0) (ho : IsOpen (μ.ker : Set G))
    (F : Probe.Frame μ) (hi : μ.IsIrreducible) : ¬ p ∣ μ.ker.index := by
  rw [frame_kernel F] at ho ⊢
  rw [Subgroup.index_ker]
  intro hd
  exact not_full_at_p b two _ ho (ResidualImage.full _ (frame_simple F hi) hd)

include b in
theorem local_prime_to_p (two : (2 : k) ≠ 0) (lc : IsLocallyConstant μ)
    (F : Probe.Frame μ) (hi : μ.IsIrreducible) : ¬ p ∣ μ.ker.index :=
  frame_prime_to_p b two (lc.isOpen_fiber 1) F hi

include b in
theorem odd_local_prime_to_p (odd : Odd p) (lc : IsLocallyConstant μ)
    (F : Probe.Frame μ) (hi : μ.IsIrreducible) : ¬ p ∣ μ.ker.index := by
  apply local_prime_to_p b _ lc F hi
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  exact odd.ne_two_of_dvd_nat (dvd_refl p)
    ((Nat.le_of_dvd (by decide) hd).antisymm (Fact.out : p.Prime).two_le)

include b in
/-- Equivalent coordinate-free formulation. The frame is supplied by a
linear equivalence, with no determinant or finiteness hypothesis. -/
theorem rank_two_prime_to_p (odd : Odd p) (lc : IsLocallyConstant μ)
    (h2 : finrank k V = 2) (hi : μ.IsIrreducible) : ¬ p ∣ μ.ker.index := by
  let _ : FiniteDimensional k V := FiniteDimensional.of_finrank_pos (by omega)
  let e : V ≃ₗ[k] k × k := LinearEquiv.ofFinrankEq _ _ (by
    rw [h2,finrank_prod,finrank_self])
  let f : (Module.End k V)ˣ ≃* Plane k :=
    (Units.mapEquiv (e.conjAlgEquiv k).toMulEquiv).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)
  let F : Probe.Frame μ := {
    b := e
    ρ := f.toMonoidHom.comp μ.asGroupHom
    act := by
      intro g x
      change e (μ g x) = e (μ g (e.symm (e x)))
      rw [e.symm_apply_apply] }
  exact odd_local_prime_to_p b odd lc F hi

end OpenKernel

#print axioms frame_simple
#print axioms frame_kernel
#print axioms not_full_at_p
#print axioms frame_prime_to_p
#print axioms local_prime_to_p
#print axioms odd_local_prime_to_p
#print axioms rank_two_prime_to_p

end ECPoints.Local.Euler
