import MRField.Release.QADualityCocycles
import MRField.Release.QADualityCofinal

/-!
# Towers with all digits in a fixed subgroup

A parameter-stable additive subgroup in the primary image is automatically
stable under the whole integral cyclotomic order. This makes invariance
independent of the twist. The corresponding inverse limit is saturated.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 7800
namespace QADuality
open MRField Orbit SAV QAInterp MRChecks.Power MRScout.Lattice
open scoped Classical
variable {k : Type} [Field k] (A : SAV.AbVar k) {p a : ℕ} [hp : Fact p.Prime]
local notation "G" => GK k
local notation "Y" => QAInterp.Trace A p a
local notation "V" => Change.fibre A p a k
local notation "X" => Tors A p a k
local notation "D" => Change.D A p a k
local notation "E" => param A p a k
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a
local notation "ρ" => QAInterp.rep (pointAction A k) p a
local notation "γ" => untwisted (pointAction A k) p a
namespace Piece
open QADuality.Trace
variable {A} (C : Piece A p a) (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
local notation "τ" => Change.model A φ hc
local notation "r₀" => ramified p a (pointAction A k) φ hc
local notation "S" => C.proj.e.range
local notation "U" => C.proj.operator
variable (H : AddSubgroup C.proj.e.range)
local notation "Z" => C.ambientGroup H
variable (hd : ∀ z, z ∈ H → C.proj.operator z ∈ H)
attribute [local instance] Arithmetic.rationalCyclotomic

def ambientGroup : AddSubgroup V :=
  H.map ((AddCommGroup.primaryComponent V p).subtype.comp C.proj.e.range.subtype)

theorem ambient_iff (y : S) : y.val.val ∈ Z ↔ y ∈ H := by
  constructor
  · rintro ⟨x,hx,h⟩
    have e : x = y := Subtype.ext (Subtype.ext h)
    rwa [← e]
  · exact fun hy => ⟨y,hy,rfl⟩

include hd in
theorem ambient_order (s : R) {y : V} (hy : y ∈ Z) : s • y ∈ Z := by
  have hz (w : V) (hw : w ∈ Z) : Coeff.z p a • w ∈ Z := by
    have hπ : ϖ • w ∈ Z := by
      rw [pi_smul]
      obtain ⟨z,hz,rfl⟩ := hw
      exact ⟨U z,hd z hz,rfl⟩
    rw [show Coeff.z p a = ϖ + 1 from (sub_add_cancel _ _).symm,add_smul,one_smul]
    exact (Z).add_mem hπ hw
  obtain ⟨q,rfl⟩ := (Coeff.primitive p a).integralPowerBasisOfPrimePow.exists_eq_aeval' s
  rw [Coeff.basis_gen]
  induction q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,add_smul]; exact (Z).add_mem hf hg
  | monomial i z =>
    rw [Polynomial.aeval_monomial]
    change ((z : R) * Coeff.z p a ^ i) • y ∈ Z
    rw [mul_smul,Int.cast_smul_eq_zsmul]
    apply (Z).zsmul_mem
    induction i with
    | zero => rw [pow_zero,one_smul];exact hy
    | succ i ih => rw [pow_succ' (Coeff.z p a) i,mul_smul]; exact hz _ ih

def retained (hd : ∀ z, z ∈ H → C.proj.operator z ∈ H) : Submodule R Y where
  carrier := {x | ∀ n, x.val n ∈ Z}
  zero_mem' := fun _ => (Z).zero_mem
  add_mem' := fun hx hy n => (Z).add_mem (hx n) (hy n)
  smul_mem' := fun s _ hx n => C.ambient_order H hd s (hx n)

theorem retained_le : C.retained H hd ≤ C.lattice := by
  intro x hx
  apply (C.range_iff x).mpr
  intro n
  obtain ⟨y,_,hy⟩ := hx n
  exact (show y.val = digitAt A x n from Subtype.ext hy) ▸ y.prop

theorem retained_iff (x : C.lattice) :
    x.val ∈ C.retained H hd ↔ ∀ n, C.component n x ∈ H :=
  forall_congr' fun n => C.ambient_iff H (C.component n x)

theorem retained_saturated {x : Y} (r : ℕ) (h : ϖ^r • x ∈ C.retained H hd) :
    x ∈ C.retained H hd := by
  intro n
  rw [← Cofinal.jump x n r]
  exact h (n+r)

theorem retained_padic (z : ℤ_[p]) {x : Y} (hx : x ∈ C.retained H hd) :
    (scalar_effective (K := k) (p := p) (a := a) A z).tate x ∈ C.retained H hd := by
  intro n
  have e := congrArg Subtype.val (scalar_level A z (digit_killed A x n))
  have he : ((scalar_effective (K := k) (p := p) (a := a) A z).tate x).val n =
      Scalars.repr z n • x.val n := e
  rw [he]
  exact (Z).nsmul_mem (hx n) _

include hd in
theorem twist_invariant (ψ : G →* Indices p a) (hc' : IsLocallyConstant ψ)
    (hs : ∀ g z, z ∈ H → (C.action φ hc).act g z ∈ H) (g : G) (z : S) (hz : z ∈ H) :
    (C.action ψ hc').act g z ∈ H := by
  apply (C.ambient_iff H _).mp
  have h := (C.ambient_iff H _).mpr (hs g z hz)
  rw [C.action_val] at h ⊢
  have eq (χ : G →* Indices p a) (hχ : IsLocallyConstant χ) :
      (Change.model A χ hχ).act g z.val.val =
      scalar p a (χ g)⁻¹ • γ g z.val.val := by
    rw [scalar_smul]
    rfl
  rw [eq] at h ⊢
  have t := C.ambient_order H hd (scalar p a (φ g)) h
  rw [← mul_smul,← map_mul,mul_inv_cancel,map_one,one_smul] at t
  exact C.ambient_order H hd _ t

end Piece
end QADuality
#print axioms QADuality.Piece.ambient_order
#print axioms QADuality.Piece.retained_le
#print axioms QADuality.Piece.retained_saturated
#print axioms QADuality.Piece.retained_padic
#print axioms QADuality.Piece.twist_invariant
