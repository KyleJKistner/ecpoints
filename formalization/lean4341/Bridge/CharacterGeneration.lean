import Bridge.NorthDetection
import Bridge.IntegralLimit
import Bridge.Model
import PrimePowerSwitch

/-!
# Finite generation without fixing the scalar action

Any cyclotomic module structure on the character group of a p-primary
group with finite p-torsion is finitely generated. Only the natural
number scalars are used on individual characters.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500
namespace ECPoints.Global.Characters
open Selmer Selmer.Duality Selmer.KummerPreimage PrimePowerSwitch
open Adic Function Module
open scoped Classical

theorem finite_of_reduction {J : Type} [CommRing J] {π : J} (c : Complete π)
    (M : Type*) [AddCommGroup M] [Module J M] (sep : Separates π M)
    (fin : Finite (ModScalar M (π ^ 1))) : Module.Finite J M := by
  let I := ModScalar M (π ^ 1)
  let : Fintype I := Fintype.ofFinite I
  have onto : Surjective (reduce π M 1) := Submodule.mkQ_surjective _
  choose rep hrep using onto
  let e := (Fintype.equivFin I).symm
  let b := Pi.basisFun J (Fin (Fintype.card I))
  let f := b.constr J (rep ∘ e)
  apply Module.Finite.of_surjective f (sep.gen c f ?_)
  intro i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact ⟨b j, by rw [LinearMap.comp_apply,show f = b.constr J (rep ∘ e) from rfl,
    Basis.constr_basis,comp_apply,hrep]⟩

variable (p : ℕ) [hp : Fact p.Prime] (a : ℕ) (K : Coef.Model p (p ^ (a+1)))
local notation "π₀" => K.C.π

theorem finite_reduction (M : Type*) [AddCommGroup M] [Module K.A M]
    (fin : Finite (ModScalar M (p : ℤ))) : Finite (ModScalar M (π₀ ^ 1)) := by
  let q : M →ₗ[ℤ] ModScalar M (p : ℤ) :=
    (LinearMap.range (LinearMap.lsmul ℤ M (p : ℤ))).mkQ
  have onto : Surjective q := Submodule.mkQ_surjective _
  choose rep hrep using onto
  apply Finite.of_surjective (fun i => reduce π₀ M 1 (rep i))
  intro y
  obtain ⟨x,rfl⟩ := (show Surjective (reduce π₀ M 1) from Submodule.mkQ_surjective _) y
  refine ⟨q x,(reduce_eq π₀ _ _ _).mpr ?_⟩
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq _).mp (hrep (q x))
  change (p : ℤ) • z = rep (q x) - x at hz
  rw [natCast_zsmul,← Nat.cast_smul_eq_nsmul K.A] at hz
  obtain ⟨w,hw⟩ := (K.C.kernel (p : K.A)).mp (by rw [map_natCast,ZMod.natCast_self])
  exact ⟨w • z,by rw [pow_one,← hz,hw,mul_smul]⟩

variable (A : Type*) [AddCommGroup A]
local notation "X" => (A →+ SAV.Selmer.QpZp p)

theorem periodic_separated [Module K.A (A →+ SAV.Selmer.QpZp p)]
    (prim : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0) : Separates π₀ X := by
  intro f hf
  apply DFunLike.ext
  intro x
  obtain ⟨n,hn⟩ := prim x
  obtain ⟨w,hw⟩ := (ramification_power K.C
    ((Nat.irreducible_iff_nat_prime p).mpr hp.out)
    (rfl : p ^ (a+1) = p ^ (a+1)) K.primitive n).symm
  obtain ⟨g,hg⟩ := (reduce_zero _ _ _).mp (hf ((p ^ (a+1)).totient * n))
  rw [← hw,mul_smul,← Nat.cast_pow,Nat.cast_smul_eq_nsmul] at hg
  rw [hg]
  change p ^ n • (((w : K.A) • g) x) = 0
  rw [← map_nsmul,hn,map_zero]

theorem finite_chars (fin : Finite (Torsion A (p : ℤ))) :
    Finite (ModScalar X (p : ℤ)) := by
  let f := dualTorsionEquiv (R := ℤ) (r := (p : ℤ))
    (by simp) (by simp) (Pruefer.extends_group p A)
  have ft : Finite (StarDual (Torsion A (p : ℤ)) (Pruefer p)) :=
    (character_bound (Pruefer.torsionBound p) _).1
  have fs := Finite.of_injective f f.injective
  let e := finiteDualEquiv p ℤ A (p : ℤ)
  suffices ∀ m : Module ℤ X, letI := m; Finite (ModScalar X (p : ℤ)) from
    this (inferInstanceAs (Module ℤ X))
  intro m
  rw [Subsingleton.elim m (contragredient p ℤ A)]
  exact Finite.of_surjective e e.surjective

theorem finite_module [Module K.A (A →+ SAV.Selmer.QpZp p)]
    (prim : ∀ x : A, ∃ n : ℕ, p ^ n • x = 0)
    (fin : Finite (Torsion A (p : ℤ))) : Module.Finite K.A X :=
  finite_of_reduction K.complete X (periodic_separated p a K A prim)
    (finite_reduction p a K X (finite_chars p A fin))

end ECPoints.Global.Characters

#print axioms ECPoints.Global.Characters.finite_module
