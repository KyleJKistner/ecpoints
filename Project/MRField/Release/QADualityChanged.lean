import MRField.Release.QADualityCocycles
import MRField.Release.QADualityCofinal

/-!
# The actual sublattice for a quotient of the primary image

Normalize by multiplying the enlarged lattice by the parameter to the
power t. The condition in the old lattice is then that the t-th digit
belongs to the prescribed kernel. Reading at n+t computes a digit of
the new lattice at n, with no further loss on subsequent reductions.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace QADuality.Lattices
open MRField MRChecks.Power MRScout.Lattice
open scoped Classical
variable {p a : ℕ} [hp : Fact p.Prime]
    {B N M : Type} [AddCommGroup B] [Module (Coeff.O p a) B] [AddCommGroup N] [AddCommGroup M]
    {U : AddMonoid.End N} {E' : AddMonoid.End M} {t : ℕ}
local notation "R" => Coeff.O p a
local notation "ϖ" => Coeff.pi p a

/-- A tower with its concrete finite readings, before changing index. -/
structure Readings (p a : ℕ) [Fact p.Prime] (B : Type) [AddCommGroup B] [Module (Coeff.O p a) B]
    (U : AddMonoid.End N) where
  component : ℕ → B →+ N
  lower_pow : ∀ n s x, (U^s) (component (n+s) x) = component n x
  scalar : ∀ n x, component n (Coeff.pi p a • x) = U (component n x)
  drop : ∀ n s x, component (n+s) (Coeff.pi p a^s • x) = component n x
  zero : ∀ n x, component n x = 0 ↔ x ∈ multiples (Coeff.pi p a) n B
  regular : MRChecks.Power.regular (Coeff.pi p a) B
  onto : Function.Surjective U
  realize : ∀ n z, (U^n) z = 0 → ∃ x, component n x = z

namespace Readings
variable (C : Readings p a B U) (J : Scale U E' t)
attribute [local instance] Arithmetic.rationalCyclotomic

private theorem extendOrder {B : Type} [AddCommGroup B] [Module (Coeff.O p a) B]
    (Z : AddSubgroup B) (step : ∀ x, x ∈ Z → ϖ • x ∈ Z)
    (s : R) {y : B} (hy : y ∈ Z) : s • y ∈ Z := by
  have root (x : B) (hx : x ∈ Z) : Coeff.z p a • x ∈ Z := by
    rw [show Coeff.z p a = ϖ + 1 from (sub_add_cancel _ _).symm,add_smul,one_smul]
    exact Z.add_mem (step x hx) hx
  obtain ⟨q,rfl⟩ := (Coeff.primitive p a).integralPowerBasisOfPrimePow.exists_eq_aeval' s
  rw [Coeff.basis_gen]
  induction q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,add_smul]; exact Z.add_mem hf hg
  | monomial i z =>
    rw [Polynomial.aeval_monomial]
    change ((z : R)*Coeff.z p a^i) • y ∈ Z
    rw [mul_smul,Int.cast_smul_eq_zsmul]
    apply Z.zsmul_mem
    induction i with
    | zero => rw [pow_zero,one_smul];exact hy
    | succ i ih => rw [pow_succ' (Coeff.z p a) i,mul_smul]; exact root _ ih

private def liftOrder {B : Type} [AddCommGroup B] [Module (Coeff.O p a) B]
    (Z : AddSubgroup B) (step : ∀ x, x ∈ Z → ϖ • x ∈ Z) : Submodule R B where
  carrier := Z
  zero_mem' := Z.zero_mem
  add_mem' := Z.add_mem
  smul_mem' := fun s _ hx => extendOrder (p := p) (a := a) Z step s hx

def changed : Submodule R B :=
  liftOrder (p := p) (a := a) (B := B) (J.out.comp (C.component t)).ker (by
    intro y hy
    have hz : J.out (C.component t y) = 0 := hy
    exact (congrArg J.out (C.scalar t y)).trans
      ((J.forward _).trans ((congrArg E' hz).trans (map_zero E'))))

local notation "L" => C.changed J

theorem changed_mem (x : B) : x ∈ L ↔ J.out (C.component t x) = 0 := Iff.rfl

theorem lower : multiples ϖ t B ≤ L := by
  intro x hx
  have h := (C.zero t x).mpr hx
  have e : C.component t x = 0 := h
  rw [C.changed_mem,e,map_zero]

theorem changed_regular : MRChecks.Power.regular ϖ L :=
  fun n _ _ h => Subtype.ext (C.regular n (congrArg Subtype.val h))

def changedLevel (n : ℕ) : L →+ level E' n :=
  ((J.out.comp (C.component (t+n))).comp (L).subtype.toAddMonoidHom).codRestrict _ fun x => by
    rw [level.mem]
    change (E'^n) (J.out (C.component (t+n) x.val)) = 0
    rw [← J.out_pow,C.lower_pow]
    exact x.prop

theorem changedLevel_val (n : ℕ) (x : L) :
    (C.changedLevel J n x).val = J.out (C.component (t+n) x.val) := rfl

theorem changedLevel_surj (n : ℕ) :
    Function.Surjective (C.changedLevel J n) := by
  intro y
  obtain ⟨z,hz,hkill⟩ := J.lift C.onto y.prop
  rw [Nat.add_comm n t] at hkill
  obtain ⟨x,he⟩ := C.realize (t+n) z hkill
  have hc : x ∈ L := by
    rw [C.changed_mem,← C.lower_pow t n,he,J.out_pow,hz]
    exact y.prop
  exact ⟨⟨x,hc⟩,Subtype.ext ((congrArg J.out he).trans hz)⟩

theorem changedLevel_reduce (n s : ℕ) (x : L) :
    level.reduce E' n s (C.changedLevel J (n+s) x) = C.changedLevel J n x := by
  apply Subtype.ext
  change (E'^s) (J.out (C.component (t+(n+s)) x.val)) = J.out (C.component (t+n) x.val)
  rw [← J.out_pow,← Nat.add_assoc,C.lower_pow (t+n) s]

variable (turn : ∀ z, J.back (J.out z) = (U^t) z)

include turn in
theorem changedLevel_back (n : ℕ) (x : L) :
    J.back (C.changedLevel J n x).val = C.component n x.val := by
  rw [changedLevel_val,turn,Nat.add_comm t n,C.lower_pow]

include turn in
theorem changedLevel_zero (n : ℕ) (x : L) :
    C.changedLevel J n x = 0 ↔ x ∈ multiples ϖ n L := by
  constructor
  · intro hx
    have he := C.changedLevel_back J turn n x
    rw [hx,ZeroMemClass.coe_zero,map_zero] at he
    obtain ⟨y,hy⟩ := (C.zero n x.val).mp he.symm
    have hz : y ∈ L := by
      have eq := congrArg Subtype.val hx
      rw [changedLevel_val,hy,C.drop] at eq
      exact eq
    exact ⟨⟨y,hz⟩,Subtype.ext hy⟩
  · rintro ⟨y,rfl⟩
    apply Subtype.ext
    change J.out (C.component (t+n) (ϖ^n • y.val)) = 0
    rw [C.drop]
    exact y.prop


open QAInterp

def changedEquiv (turn : ∀ z, J.back (J.out z) = (U^t) z) (n : ℕ) :
    Dig ϖ n L ≃+ level E' n := by
  let q : Dig ϖ n L →+ level E' n :=
    QuotientAddGroup.lift (multiples ϖ n L).toAddSubgroup (C.changedLevel J n)
      (fun x hx => (C.changedLevel_zero J turn n x).mpr hx)
  apply AddEquiv.ofBijective q
  constructor
  · apply (injective_iff_map_eq_zero q).mpr
    intro x hx
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((C.changedLevel_zero J turn n x).mp hx)
  · intro y
    obtain ⟨x,rfl⟩ := C.changedLevel_surj J n y
    exact ⟨Submodule.Quotient.mk x,rfl⟩

theorem changedEquiv_mk (n : ℕ) (x : L) :
    C.changedEquiv J turn n (Submodule.Quotient.mk x) = C.changedLevel J n x := rfl

include turn in
theorem changed_finite (n : ℕ) [Finite (level E' n)] :
    Finite (Dig ϖ n L) :=
  Finite.of_equiv _ (C.changedEquiv J turn n).symm.toEquiv

end Readings
end QADuality.Lattices
#print axioms QADuality.Lattices.Readings.lower
#print axioms QADuality.Lattices.Readings.changed_regular
#print axioms QADuality.Lattices.Readings.changedLevel_surj
#print axioms QADuality.Lattices.Readings.changedLevel_reduce
#print axioms QADuality.Lattices.Readings.changedLevel_back
#print axioms QADuality.Lattices.Readings.changedLevel_zero
#print axioms QADuality.Lattices.Readings.changedEquiv
#print axioms QADuality.Lattices.Readings.changed_finite
