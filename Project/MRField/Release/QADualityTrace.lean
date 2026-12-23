import MRField.Release.QADualityPrimary
import MRField.Release.QAInterpPoints

/-!
# The action on the actual trace inverse limit

A single effective primary endomorphism induces an integral linear
endomorphism of QAInterp.Trace. It commutes with the untwisted action
and preserves common local boundaries with arbitrary prescribed rotations.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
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

namespace Trace
theorem transition (x : Y) (n : ℕ) : D (x.val (n+1)) = x.val n :=
  (pi_smul _).symm.trans (x.prop.2 n)

theorem killed (x : Y) (n : ℕ) : (D^n) (x.val n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact x.prop.1
  | succ n ih => rw [pow_succ D,end_mul,transition,ih]

def digitAt (x : Y) (n : ℕ) : X :=
  ⟨x.val n,AddCommGroup.mem_primaryComponent.mpr ⟨n,
    (ramified p a (pointAction A k) (1 : G →* Indices p a) (IsLocallyConstant.const _)).killed
      (killed A x n)⟩⟩

theorem digit_killed (x : Y) (n : ℕ) : (E^n) (digitAt A x n) = 0 :=
  (Primary.killed p).mpr (killed A x n)

theorem digit_step (x : Y) (n : ℕ) : E (digitAt A x (n+1)) = digitAt A x n :=
  Subtype.ext (transition A x n)

theorem digit_pow (x : Y) (n m : ℕ) :
    digitAt A (ϖ^m • x) n = (E^m) (digitAt A x n) := by
  induction m with
  | zero => rw [pow_zero,one_smul,pow_zero];rfl
  | succ m ih =>
    rw [pow_succ' ϖ,mul_smul,pow_succ' E,end_mul,← ih]
    exact Subtype.ext (pi_smul _)

theorem scalar_of_delta {M : Type} [AddCommGroup M] {U : AddMonoid.End (Points p a M)}
    (h : Commute U (delta p a M)) (c : R) (x : Points p a M) :
    U (c • x) = c • U x := by
  have e : Commute U (root p a M) := by
    have ht := h.add_right (Commute.one_right _)
    unfold delta at ht
    rwa [sub_add_cancel] at ht
  exact DFunLike.congr_fun (Coeff.commutes _ (polynomial p a M) e c).eq x

theorem ambient_scalar {U : AddMonoid.End V} (hU : U ∈ simultaneous A p a k)
    (c : R) (x : V) : U (c • x) = c • U x := by
  have h : Preserves A (1 : G →* Indices p a) (IsLocallyConstant.const _) U := hU _ _
  exact scalar_of_delta (M := Geom A) (U := U) h.comm c x

theorem untwisted_eq (g : G) (x : V) :
    γ g x = (Change.model A (1 : G →* Indices p a) (IsLocallyConstant.const _)).act g x := by
  apply Subtype.ext
  funext i
  change (pointAction A k).act g (x.val i) = (pointAction A k).act g
    (x.val ((1 : Indices p a)⁻¹ * i))
  rw [inv_one,one_mul]

theorem ambient_galois {U : AddMonoid.End V} (hU : U ∈ simultaneous A p a k)
    (g : G) (x : V) : U (γ g x) = γ g (U x) := by
  have h : Preserves A (1 : G →* Indices p a) (IsLocallyConstant.const _) U := hU _ _
  rw [untwisted_eq,untwisted_eq]
  exact DFunLike.congr_fun (h.stable g).symm.eq x
end Trace
end QADuality
#print axioms QADuality.Trace.digit_pow
#print axioms QADuality.Trace.ambient_scalar
#print axioms QADuality.Trace.ambient_galois
