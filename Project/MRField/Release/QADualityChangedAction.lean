import MRField.Release.QADualityChanged
import MRField.Release.QADualitySelmer
import MRField.Release.QADualityTowerBound

/-!
# A lattice change on the trace image

The finite action is transported by the prescribed quotient. Its
kernel is independent of character. A cochain with integral local
conditions and values in this sublattice gives a locally constant
cocycle at each new precision.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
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
abbrev Lattices.Readings.digits {B N M : Type} [AddCommGroup B] [Module (Coeff.O p a) B]
    [AddCommGroup N] [AddCommGroup M] {U : AddMonoid.End N} {E' : AddMonoid.End M} {t : ℕ}
    (c : Lattices.Readings p a B U) (j : Scale U E' t) (n : ℕ) :=
  Dig (Coeff.pi p a) n (c.changed j)

namespace Piece
variable {A} (C : Piece A p a) [NumberField k]
local notation "U" => C.proj.operator
local notation "S" => C.proj.e.range
open Lattices

def readings : Readings p a C.lattice U where
  component := C.component
  lower_pow := C.component_pow
  scalar n x := Subtype.ext (Subtype.ext (pi_smul _))
  drop n s x := Subtype.ext (Subtype.ext (Cofinal.jump x.val n s))
  zero n x := by
    rw [← C.toLevel_zero]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  regular := C.regular
  onto := C.surjective
  realize n z hz := by
    obtain ⟨x,hx⟩ := C.toLevel_surj n ⟨z,hz⟩
    exact ⟨x,congrArg Subtype.val hx⟩

variable {M : Type} [AddCommGroup M] {E' : AddMonoid.End M} {t : ℕ}
    (J : Scale C.proj.operator E' t)
local notation "L" => C.readings.changed J

theorem changed_finite (turn : ∀ z, J.back (J.out z) = (U^t) z) (n : ℕ) :
    Finite (C.readings.digits J n) := by
  let : Finite (level E' n) := J.finite C.surjective (C.level_finite (n+t))
  exact C.readings.changed_finite J turn n

variable (φ : GK k →* Indices p a) (hc : IsLocallyConstant φ)
    (β : DiscreteAction (GK k) M)
    (eq : ∀ g z, J.out ((C.action φ hc).act g z) = β.act g (J.out z))

include eq in
theorem changed_stable (g : G) {x : C.lattice} (hx : x ∈ L) :
    C.representation g x ∈ L := by
  have ht : scalar p a (φ g)⁻¹ • C.representation g x ∈ L := by
    have hz : J.out (C.component t x) = 0 := hx
    exact (congrArg J.out (C.component_act φ hc g t x)).trans
      ((eq g _).trans ((congrArg (β.act g) hz).trans (map_zero _)))
  have he := (L).smul_mem (scalar p a (φ g)) ht
  rw [← mul_smul,← map_mul,mul_inv_cancel,map_one,one_smul] at he
  exact he

def adjusted (n : ℕ) (x : G → C.lattice) (h : ∀ g, x g ∈ L) (g : G) : level E' n :=
  C.readings.changedLevel J n ⟨x g,h g⟩

theorem adjusted_val (n : ℕ) (x : G → C.lattice) (h : ∀ g, x g ∈ L) (g : G) :
    (C.adjusted J n x h g).val = J.out (C.component (t+n) (x g)) := rfl

theorem adjusted_reduce (n s : ℕ) (x : G → C.lattice) (h : ∀ g, x g ∈ L) (g : G) :
    level.reduce E' n s (C.adjusted J (n+s) x h g) = C.adjusted J n x h g :=
  C.readings.changedLevel_reduce J n s ⟨x g,h g⟩

include eq in
theorem adjusted_crossed (st : β.stable E') (n : ℕ)
    (x : G → C.lattice) (h : ∀ g, x g ∈ L) (hx : x ∈ C.integral φ hc) :
    (level.action n st).crossed (C.adjusted J n x h) := by
  refine ⟨?_,fun g u => Subtype.ext ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      (integral_crossed hx (t+n)).1 g] with u hu
    exact Subtype.ext (congrArg J.out (show C.component (t+n) (x u) = C.component (t+n) (x g)
      from Subtype.ext (Subtype.ext hu)))
  · change J.out (C.component (t+n) (x (g*u))) =
      J.out (C.component (t+n) (x g)) + β.act g (J.out (C.component (t+n) (x u)))
    have he := (congrArg (C.component (t+n)) (integral_cross hx g u)).trans
      ((map_add (C.component (t+n)) _ _).trans
        (congrArg (C.component (t+n) (x g) + ·) (C.component_act φ hc g (t+n) (x u))))
    exact (congrArg J.out he).trans ((map_add J.out _ _).trans
      (congrArg (J.out (C.component (t+n) (x g)) + ·) (eq g _)))

end Piece
end QADuality
#print axioms QADuality.Piece.readings
#print axioms QADuality.Piece.changed_finite
#print axioms QADuality.Piece.changed_stable
#print axioms QADuality.Piece.adjusted_reduce
#print axioms QADuality.Piece.adjusted_crossed
