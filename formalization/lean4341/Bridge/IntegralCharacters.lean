import Bridge.IntegralSpecialize
import Bridge.NorthDetection

/-!
# Separation of character modules and integral cokernel exponents
-/

noncomputable section
set_option autoImplicit false
namespace ECPoints.Global.Characters
open Selmer Duality KummerPreimage

variable {A : Type*} [AddCommGroup A] {J : Type} [CommRing J] [StarRing J]
  [Module J A] (p : ℕ) [Fact p.Prime] {N : ℕ} (C : Cyclo.Data J (ZMod p) N)

theorem separated (prim : ∀ a : A, ∃ n : ℕ, C.π ^ n • a = 0) :
    letI := contragredient p J A
    Adic.Separates C.π (A →+ SAV.Selmer.QpZp p) := by
  let := contragredient p J A
  intro f hf
  ext a
  obtain ⟨n,hn⟩ := prim a
  obtain ⟨g,rfl⟩ := (Adic.reduce_zero _ _ n).mp (hf n)
  have he : star (C.π ^ n) • a = 0 :=
    kill_dvd (by rw [star_pow]; exact pow_dvd_pow_of_dvd C.associated.symm.dvd n) hn
  rw [contragredient_apply,he,map_zero]
  rfl

theorem integral_exponent (prim : ∀ a : A, ∃ n : ℕ, C.π ^ n • a = 0) (r : ℕ) :
    letI := contragredient p J A
    (∀ f : A →+ SAV.Selmer.QpZp p, C.π ^ r • f = 0) ↔
      ∀ a : A, C.π ^ r • a = 0 := by
  let := contragredient p J A
  constructor
  · intro h
    apply (sav_exponent p C (Nat.lt_succ_self r) prim).mp
    intro x
    obtain ⟨f,rfl⟩ := Submodule.mkQ_surjective
      (LinearMap.range (LinearMap.lsmul J (A →+ SAV.Selmer.QpZp p) (C.π ^ (r+1)))) x
    rw [← map_smul,h,map_zero]
  · intro h f
    apply DFunLike.ext
    intro a
    have he : star (C.π ^ r) • a = 0 :=
      kill_dvd (by rw [star_pow]; exact pow_dvd_pow_of_dvd C.associated.symm.dvd r) (h a)
    rw [contragredient_apply,he,map_zero]
    rfl

end ECPoints.Global.Characters

#print axioms ECPoints.Global.Characters.separated
#print axioms ECPoints.Global.Characters.integral_exponent
