import MRField.Release.QAInterpActual
import MRField.IndependentLabels

/-! # The isogenous lattice inside the original Tate tower -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500
namespace MRField.ChangeLattice
open Ambient Orbit Isogeny QAInterp MRChecks.Power SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t b : ℕ} [Fact p.Prime] (N : Candidates A p t b)
local notation "ϖ" => Coeff.pi p t
local notation "R" => Coeff.O p t
local notation "M" => Trace A p t
local notation "D" => delta p t (Geom A)
local notation "Y" => Points p t (Geom A)

attribute [local instance] Coeff.rat_cyc

theorem scalars (x : Y) (hx : x ∈ N.C) (a : R) : a • x ∈ N.C := by
  have hz (y : Y) (hy : y ∈ N.C) : Coeff.z p t • y ∈ N.C := by
    have h : ϖ • y ∈ N.C := by rw [pi_smul]; exact N.step hy
    rw [show Coeff.z p t = ϖ + 1 by simp [Coeff.pi],add_smul,one_smul]
    exact N.C.add_mem h hy
  have hp (n : ℕ) : Coeff.z p t ^ n • x ∈ N.C := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ' (Coeff.z p t),mul_smul]; exact hz _ ih
  obtain ⟨q,rfl⟩ := (Coeff.primitive p t).integralPowerBasisOfPrimePow.exists_eq_aeval' a
  rw [Coeff.basis_gen]
  induction q using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add,add_smul]
    exact N.C.add_mem hf hg
  | monomial i c =>
    rw [Polynomial.aeval_monomial,mul_smul]
    simpa only [Algebra.algebraMap_eq_smul_one,smul_assoc,one_smul] using N.C.zsmul_mem (hp i) c

def carrier : Submodule R M where
  carrier := {x | x.val b ∈ N.C}
  zero_mem' := N.C.zero_mem
  add_mem' := fun hx hy => N.C.add_mem hx hy
  smul_mem' a _ hx := scalars N _ hx a

theorem shift_at (x : M) (i s : ℕ) : (ϖ^s • x).val (i+s) = x.val i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ' ϖ,mul_smul,← Nat.add_assoc]
    exact ((ϖ^s • x).prop.2 (i+s)).trans ih

theorem inside (x : M) : ϖ^b • x ∈ carrier N := by
  change (ϖ^b • x).val b ∈ N.C
  have e : (ϖ^b • x).val b = 0 := (value_zero _ b).mpr ⟨x,rfl⟩
  rw [e]
  exact N.C.zero_mem

theorem invariant (g : GK k) (x : M) (hx : x ∈ carrier N) : actionOn A p t g x ∈ carrier N := by
  have he : (actionOn A p t g x).val b =
      (mixed (pointAction A k) p t).act (g,1) (x.val b) := by
    apply Subtype.ext
    funext i
    change (pointAction A k).act g ((x.val b).val i) =
      (pointAction A k).act g ((x.val b).val ((1 : Indices p t)⁻¹ * i))
    rw [inv_one,one_mul]
  change (actionOn A p t g x).val b ∈ N.C
  rw [he]
  exact N.stable _ hx

def representation : GK k →* Module.End R (carrier N) where
  toFun g := ((actionOn A p t g).comp (carrier N).subtype).codRestrict _
    (fun x => invariant N g x.val x.prop)
  map_one' := LinearMap.ext (fun x => Subtype.ext (show actionOn A p t 1 x.val = x.val by
    rw [map_one];rfl))
  map_mul' g h := LinearMap.ext (fun x => Subtype.ext (show actionOn A p t (g*h) x.val =
    actionOn A p t g (actionOn A p t h x.val) by rw [map_mul];rfl))

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.inside
#print axioms MRField.ChangeLattice.invariant
