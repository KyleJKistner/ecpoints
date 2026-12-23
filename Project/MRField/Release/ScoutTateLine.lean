import MRField.Arch
import MRField.Release.Bridge.ArithmeticKummer
import OAI.NumberTheory.Transcendence.Arith.CentralLift.Ninety

/-!
# Scalar coordinates on the same Tate line as the arithmetic bridge

Use the isomorphism of algebraic closures already chosen by MRField.
For every nonzero order the coordinate is equivariant for the existing
cyclotomic character. Raising to the quotient of two orders is reduction.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4300
namespace MRScout.Line
open OAI.NumberTheory.Transcendence Arith Arith.CentralLift ECPoints.Global
open MRField.Arch
variable (K : Type) [Field K] [NumberField K]
local notation "U" => (AlgebraicClosure K)ˣ
local notation "G" => SAV.GK K

def root (n : ℕ) : ZMod n →+ Additive U :=
  AddMonoidHom.mk'
    (fun a => Additive.ofMul (Units.mk0 ((iso K).symm (tateChar n a))
      ((map_ne_zero _).mpr (tateChar_ne_zero _)))) (by
      intro x y
      apply congrArg Additive.ofMul
      apply Units.ext
      change (iso K).symm (tateChar n (x+y)) = (iso K).symm _ * (iso K).symm _
      rw [AddChar.map_add_eq_mul,map_mul])

theorem read_root {n : ℕ} (a : ZMod n) :
    iso K (root K n a).toMul.val = tateChar n a :=
  (iso K).apply_symm_apply _

theorem unique (n : ℕ) [NeZero n] : Function.Injective (root K n) := by
  intro x y e
  apply injective_tateChar n
  rw [← read_root K x, ← read_root K y, e]

theorem power {n : ℕ} (x : ZMod n) : (root K n x).toMul ^ n = 1 := by
  apply Units.ext
  apply (iso K).injective
  rw [Units.val_pow_eq_pow_val,map_pow,read_root K x,Units.val_one,map_one,tateChar_pow]

theorem exists_root (n : ℕ) [NeZero n] (z : Additive U) (hz : z.toMul ^ n = 1) :
    ∃ a, root K n a = z := by
  have h : iso K z.toMul.val ^ n = 1 := by
    rw [← map_pow,← Units.val_pow_eq_pow_val,hz,Units.val_one,map_one]
  obtain ⟨a,ha⟩ := exists_tateChar h
  refine ⟨a,congrArg Additive.ofMul (Units.ext ((iso K).injective ?_))⟩
  exact (read_root K a).trans ha

theorem equivariant {n : ℕ} (g : G) (x : ZMod n) :
    root K n (tateLine (number K) n (group K g) * x) =
      Additive.ofMul (spin g (root K n x).toMul) := by
  apply congrArg Additive.ofMul
  apply Units.ext
  apply (iso K).injective
  change iso K (root K n (tateLine (number K) n (group K g) * x)).toMul.val = _
  rw [read_root]
  change tateChar n ((modCyc n (group K g).val).val * x) =
    iso K (g (root K n x).toMul.val)
  rw [← gal_tateChar,← read_root K x]
  change iso K (g ((iso K).symm (iso K (root K n x).toMul.val))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem lower {m n : ℕ} [NeZero n] (h : m ∣ n) (x : ZMod n) :
    (root K n x).toMul ^ (n / m) = (root K m x.cast).toMul := by
  apply Units.ext
  apply (iso K).injective
  rw [Units.val_pow_eq_pow_val,map_pow,read_root,read_root,tateChar_pow_div h]

end MRScout.Line
#print axioms MRScout.Line.exists_root
#print axioms MRScout.Line.equivariant
#print axioms MRScout.Line.lower
