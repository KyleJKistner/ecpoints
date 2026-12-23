import MRField.Release.QADualityCocycles
import MRField.Release.QADualityCofinal

/-!
# Integral Selmer cochains on the trace tower

Use the host local tests after every number field lift at every level.
The tests form a saturated integral submodule. Projection, removing a
parameter power and changing representatives by tower boundaries preserve
the tests. This also applies to towers without global point witnesses.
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
open QADuality.Trace
variable (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
local notation "τ" => Change.model A φ hc
local notation "𝒜" => Change.allowed A φ hc
namespace Trace
attribute [local instance] Arithmetic.rationalCyclotomic

theorem order_allowed (s : R) {z : G → V} (hz : z ∈ 𝒜) : s • z ∈ 𝒜 := by
  have root (w : G → V) (hw : w ∈ 𝒜) : Coeff.z p a • w ∈ 𝒜 := by
    have hπ : ϖ • w ∈ 𝒜 := by
      have eq : ϖ • w = pointwise D w := funext fun g => pi_smul (w g)
      rw [eq]
      exact Change.closed A φ hc hw
    rw [show Coeff.z p a = ϖ + 1 from (sub_add_cancel _ _).symm,add_smul,one_smul]
    exact (𝒜).add_mem hπ hw
  obtain ⟨q,rfl⟩ := (Coeff.primitive p a).integralPowerBasisOfPrimePow.exists_eq_aeval' s
  rw [Coeff.basis_gen]
  induction q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,add_smul]; exact (𝒜).add_mem hf hg
  | monomial i b =>
    rw [Polynomial.aeval_monomial]
    change ((b : R) * Coeff.z p a ^ i) • z ∈ 𝒜
    rw [mul_smul,Int.cast_smul_eq_zsmul]
    apply (𝒜).zsmul_mem
    induction i with
    | zero => rw [pow_zero,one_smul];exact hz
    | succ i ih => rw [pow_succ' (Coeff.z p a) i,mul_smul]; exact root _ ih

def integral : Submodule R (G → Y) where
  carrier := {f | ∀ n, (fun g => (f g).val n) ∈ 𝒜}
  zero_mem' := fun _ => (𝒜).zero_mem
  add_mem' := fun hx hy n => (𝒜).add_mem (hx n) (hy n)
  smul_mem' := fun s _ hx n => order_allowed A φ hc s (hx n)

theorem integral_saturated {f : G → Y} (b : ℕ) (h : ϖ^b • f ∈ integral A φ hc) :
    f ∈ integral A φ hc := by
  intro n
  have eq : (fun g => ((ϖ^b • f) g).val (n+b)) = fun g => (f g).val n :=
    funext fun g => Cofinal.jump (f g) n b
  rw [← eq]
  exact h (n+b)

theorem integral_effective {u : AddMonoid.End X} (hu : Effective A u) {f : G → Y}
    (hf : f ∈ integral A φ hc) : (fun g => hu.tate (f g)) ∈ integral A φ hc :=
  fun n => hu.allowed φ hc (fun g => digitAt A (f g) n)
    (fun g => digit_killed A (f g) n) (hf n)

theorem integral_padic (z : ℤ_[p]) {f : G → Y} (hf : f ∈ integral A φ hc) :
    (fun g => (scalar_effective (K := k) (p := p) (a := a) A z).tate (f g)) ∈ integral A φ hc :=
  integral_effective A φ hc _ hf

theorem integral_boundary (v : Y) :
    (fun g => scalar p a (φ g)⁻¹ • ρ g v - v) ∈ integral A φ hc := by
  intro n
  apply Change.d_allowed
  refine ⟨v.val n,funext fun g => ?_⟩
  change (τ).boundary (v.val n) g = scalar p a (φ g)⁻¹ • γ g (v.val n) - v.val n
  rw [scalar_smul]
  rfl

end Trace

namespace Piece
variable {A} (C : Piece A p a)

def integral : Submodule R (G → C.lattice) := (Trace.integral A φ hc).comap C.coeCochain

theorem project_integral {f : G → Y} (hf : f ∈ Trace.integral A φ hc) :
    (fun g => C.project (f g)) ∈ C.integral φ hc :=
  Trace.integral_effective A φ hc C.effective hf

theorem integral_saturated {x : G → C.lattice} (b : ℕ) (hx : ϖ^b • x ∈ C.integral φ hc) :
    x ∈ C.integral φ hc :=
  Trace.integral_saturated A φ hc (f := C.coeCochain x) b hx

theorem integral_boundary (v : C.lattice) :
    (fun g => scalar p a (φ g)⁻¹ • C.representation g v - v) ∈ C.integral φ hc :=
  Trace.integral_boundary A φ hc v.val

variable {C φ hc} {x : GK k → C.lattice}

theorem FromPoints.integral (h : C.FromPoints φ hc x) : x ∈ C.integral φ hc :=
  fun n => h.allowed n

def reading (h : x ∈ C.integral φ hc) (n : ℕ) : Change.selmer A φ hc n :=
  ⟨⟨_,h n⟩,(Change.selmer_iff A φ hc _ n).mpr fun g => killed A (x g).val n⟩

theorem integral_crossed (h : x ∈ C.integral φ hc) (n : ℕ) :
    (τ).crossed (fun g => (x g).val.val n) := (h n).1

theorem integral_cross (h : x ∈ C.integral φ hc) (g t : G) :
    x (g*t) = x g + scalar p a (φ g)⁻¹ • C.representation g (x t) := by
  apply Subtype.ext
  apply Subtype.ext
  funext n
  change (x (g*t)).val.val n = (x g).val.val n + scalar p a (φ g)⁻¹ • γ g ((x t).val.val n)
  rw [scalar_smul]
  exact (integral_crossed h n).2 g t

end Piece
end QADuality
#print axioms QADuality.Trace.integral_saturated
#print axioms QADuality.Trace.integral_padic
#print axioms QADuality.Piece.project_integral
#print axioms QADuality.Piece.integral_boundary
#print axioms QADuality.Piece.integral_saturated
#print axioms QADuality.Piece.FromPoints.integral
#print axioms QADuality.Piece.reading
#print axioms QADuality.Piece.integral_cross
