import Bridge.ProcyclicPowerCharacteristic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Faithful integral cyclotomic action on the primitive variety

The operator is the actual group scheme rotation. The cyclotomic
quotient acts faithfully because it is an algebraic domain over
the integers and the endomorphism ring has characteristic zero.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 7300

namespace ECPoints.Global.RelativeVariety.Model
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve CategoryTheory
open scoped Fin.CommRing Classical

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {k : ℕ}
  {α : Additive GQ →+ Fin (p.val ^ (k+1))} (D : Model E p k α)
local notation "F" => Fin (p.val ^ (k+1))
local notation "Z" => ZMod (p.val ^ (k+1))
local notation "P" => SAV.AbVar.Point (variety E) (AlgebraicClosure ℚ)
local notation "A" => SAV.AbVar.Point (Model.variety D) (AlgebraicClosure ℚ)
local notation "e₀" => Curve.points E (AlgebraicClosure ℚ)

local notation "M" => D.image
local notation "S" => CategoryTheory.End (ImageModel.B (Model.image D))
local notation "N" => p.val ^ (k+1)

open Polynomial
local notation "Φ" => cyclotomic (N) ℤ

theorem cyclotomic_rotation : aeval (R := ℤ) D.image.rotation (Φ) = 0 := by
  rw [cyclotomic_prime_pow_eq_geom_sum p.property]
  simp only [map_sum,map_pow,aeval_X,Finset.sum_range,← pow_mul]
  exact D.image.rotation_norm (pow_succ p.val k)

def orderMap : AdjoinRoot (Φ) →+* (S) :=
  Ideal.Quotient.lift (Ideal.span {(Φ)}) (aeval D.image.rotation).toRingHom (by
    intro f hf
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
    change aeval D.image.rotation ((Φ) * g) = 0
    rw [map_mul,D.cyclotomic_rotation,zero_mul])

theorem orderMap_root : D.orderMap (AdjoinRoot.root (Φ)) = D.image.rotation :=
  aeval_X _


theorem orderMap_injective : Function.Injective D.orderMap := by
  let := D.end_charZero
  let : IsDomain (AdjoinRoot (Φ)) :=
    AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible (pow_pos p.property.pos (k+1))).prime
  let : Module.Finite ℤ (AdjoinRoot (Φ)) := (cyclotomic.monic (N) ℤ).finite_adjoinRoot
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra ne
  obtain ⟨r,hr,hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := ℤ) x).exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ne)
  have eq := map_dvd D.orderMap hd
  rw [hx,zero_dvd_iff] at eq
  change D.orderMap (r : AdjoinRoot (Φ)) = 0 at eq
  rw [map_intCast,Int.cast_eq_zero] at eq
  exact hr eq

end ECPoints.Global.RelativeVariety.Model

#print axioms ECPoints.Global.RelativeVariety.Model.cyclotomic_rotation
#print axioms ECPoints.Global.RelativeVariety.Model.orderMap_root
#print axioms ECPoints.Global.RelativeVariety.Model.orderMap_injective
