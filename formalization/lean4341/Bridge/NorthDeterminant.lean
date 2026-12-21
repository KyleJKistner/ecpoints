import Bridge.NorthCokernel

/-!
# A sufficient determinant test and an exact exponent test

Any nonzero determinant at precision m bounds the whole infinite
Selmer group by π^(m-1). A divisor test can give a sharper bound.
The only hypothesis on the matrix is its cokernel interpretation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8200
set_option synthInstance.maxHeartbeats 230000
namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology
open Selmer KummerPreimage Primitive Matrix Duality Normalize
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open scoped Classical ECPoints.Tate

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (K : Coef.Model p.val p.val) (α : Additive North.GQ →+ Fin p.val)
  {m d : ℕ}

local notation "C" => K.C
local notation "S" => absoluteSelWith E p K.C α
local notation "T" => SAV.Selmer.QpZp p.val

theorem annihilate {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (Y : Matrix I I R) (x : Coker Y) : Y.det • x = 0 := by
  let P := LinearMap.range (differential Y)
  obtain ⟨v,rfl⟩ := P.mkQ_surjective x
  rw [← map_smul]
  apply (Submodule.Quotient.mk_eq_zero P).mpr
  refine ⟨Y.adjugate *ᵥ v,?_⟩
  change Y *ᵥ (Y.adjugate *ᵥ v) = _
  rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]

theorem top_power {N : ℕ} (K : Coef.Model p.val N) (x : K.C.R m) (hx : x ≠ 0) :
    x ∣ K.C.fJ m (K.C.π ^ (m-1)) := by
  obtain ⟨a,rfl⟩ := K.C.onto m x
  have h : a ≠ 0 := fun e => hx (by rw [e,map_zero])
  obtain ⟨n,u,rfl⟩ := K.C.uniformizer.factor a h
  have hn : n < m := by
    by_contra! hn
    exact hx ((K.C.ker m _).mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _))
  exact map_dvd (K.C.fJ m) ((associated_mul_unit_left _ _ u.isUnit).dvd.trans
    (pow_dvd_pow _ (show n ≤ m-1 by omega)))

variable (Y : Matrix (Fin d) (Fin d) (K.C.R m)) (hY : Presents E p K α m Y)

include hY in
theorem det_divides {r : ℕ} (lt : r < m) (hd : Y.det ∣ (C).fJ m ((C).π ^ r)) :
    letI := absoluteModule E p (C)
    ∀ a : (S), (C).π ^ r • a = 0 :=
  (exponent E p K α Y hY lt).mp fun x => Characters.kill_dvd hd (annihilate Y x)

include hY in
theorem det_nonzero (hm : 0 < m) (hd : Y.det ≠ 0) :
    letI := absoluteModule E p (C)
    ∀ a : (S), (C).π ^ (m-1) • a = 0 :=
  det_divides E p K α Y hY (Nat.sub_lt hm Nat.zero_lt_one) (top_power p K _ hd)

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.det_divides
#print axioms ECPoints.Global.NorthBridge.Signed.det_nonzero
