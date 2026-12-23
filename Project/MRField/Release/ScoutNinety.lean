import OAI.NumberTheory.ShaAV.Statement.H1
import OAI.NumberTheory.Transcendence.Arith.CentralLift.Ninety

/-!
# Continuous Hilbert 90 for the finite-level cup

A primitive in the units of the algebraic closure normalizes to one
in the roots of unity. This works for any positive exponent.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace MRScout.Roots
open Filter Topology OAI.NumberTheory.Transcendence.Arith.CentralLift
variable {K : Type} [Field K] {n : ℕ}
local notation "U" => (AlgebraicClosure K)ˣ
local notation "G" => SAV.GK K

theorem extract (hn : 0 < n) (a : U) : ∃ b : U, b ^ n = a := by
  obtain ⟨b,h⟩ := IsAlgClosed.exists_pow_nat_eq a.val hn
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at h
    exact a.ne_zero h.symm
  exact ⟨Units.mk0 b hb,Units.ext (by simpa using h)⟩

theorem normalize [CharZero K] (hn : 0 < n) (z : G → U) (lc : IsLocallyConstant z)
    (pair : G → G → U) (h : ∀ g u, z g * spin g (z u) / z (g*u) = pair g u)
    (hp : ∀ g u, pair g u ^ n = 1) :
    ∃ c : G → U, IsLocallyConstant c ∧ (∀ g, c g ^ n = 1) ∧
      ∀ g u, c g * spin g (c u) / c (g*u) = pair g u := by
  have pow (g u : G) : z (g*u) ^ n = z g ^ n * spin g (z u ^ n) := by
    have eq := hp g u
    rw [← h,div_pow,mul_pow,div_eq_one,← map_pow] at eq
    exact eq.symm
  have one : z 1 ^ n = 1 := by
    have e := pow 1 1
    rw [map_one,MulAut.one_apply,one_mul] at e
    exact (mul_left_cancel (show z 1 ^ n * (1 : U) = _ from (mul_one _).trans e)).symm
  obtain ⟨a,ha⟩ := ninety (MonoidHom.id G) continuous_id (fun g => z g ^ n) pow
    ((lc.eventually_eq 1).mono fun _ e => (congrArg (· ^ n) e).trans one)
    (fun g e => (congrArg (fun t => z t ^ n) (show g = 1 from e)).trans one)
  obtain ⟨b,hb⟩ := extract hn a
  subst a
  let c (g : G) := z g / (b / spin g b)
  refine ⟨c, ?_,?_,?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
    filter_upwards [lc.eventually_eq g, SAV.eventually_apply_eq g b.val] with u hu he
    have eb : spin u b = spin g b := Units.ext he
    exact congrArg₂ (· / ·) hu (congrArg (b / ·) eb)
  · intro g
    have eq : z g ^ n = b ^ n / spin g (b ^ n) := ha g
    rw [show c g = z g / (b / spin g b) from rfl,div_pow,div_pow,eq,map_pow, div_self']
  · intro g u
    rw [← h]
    simp only [c,map_div,map_mul,MulAut.mul_apply]
    apply Additive.ofMul.injective
    have md (x y : U) : Additive.ofMul (x / y) = Additive.ofMul x - Additive.ofMul y := rfl
    have mm (x y : U) : Additive.ofMul (x * y) = Additive.ofMul x + Additive.ofMul y := rfl
    simp only [md,mm]
    abel

end MRScout.Roots
#print axioms MRScout.Roots.normalize
