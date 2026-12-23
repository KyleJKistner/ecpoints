import MRField.Release.QADualityPiece
import MRField.Release.QADualityLocal

/-!
# Kummer representatives in a chosen constituent

The same statement about all finite levels controls the crossed
equation, the common local test, vanishing at quiet inertia, and the
actual Selmer cocycle on the ambient trace group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 270000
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

/-- A point cochain in the selected lattice. The ambient divisors are
not required to be torsion or to be the values of one compatible tower. -/
def FromPoints (x : G → C.lattice) : Prop :=
  ∀ n, ∃ y : V, ∀ g, (x g).val.val n = (τ).boundary y g

def fromTower (Z : PointTower A p a φ hc) : G → C.lattice :=
  fun g => C.project (kummer A Z g)

theorem fromTower_spec (Z : PointTower A p a φ hc) : C.FromPoints φ hc (C.fromTower φ hc Z) := by
  intro n
  obtain ⟨U,hU,e⟩ := C.effective.tate_approx n
  have hu : Preserves A φ hc U := hU φ hc
  exact ⟨U (Z.y n),fun g => (e (kummer A Z g)).trans ((τ).boundary_map hu.stable _ _).symm⟩

/-- Triviality after mapping the given level to the divisible constituent.
Its witness may have arbitrarily large order. -/
def KilledAt (x : G → C.lattice) (n : ℕ) : Prop :=
  ∃ y : C.proj.e.range, ∀ g, (x g).val.val n = (τ).boundary y.val.val g

def Supported (x : G → C.lattice) : Prop := ∃ n, ¬C.KilledAt φ hc x n

theorem killed_zero (x : G → C.lattice) : C.KilledAt φ hc x 0 := by
  refine ⟨0,fun g => ?_⟩
  change _ = (τ).boundary 0 g
  rw [DiscreteAction.boundary,map_zero,sub_zero]
  exact (x g).val.prop.1

theorem primitive {x : G → C.lattice} (h : ¬C.KilledAt φ hc x 1) :
    x ∉ multiples ϖ 1 (G → C.lattice) := by
  intro e
  apply h
  refine ⟨0,fun g => ?_⟩
  change _ = (τ).boundary 0 g
  rw [DiscreteAction.boundary,map_zero,sub_zero]
  exact (value_zero _ 1).mpr ((C.multiples_iff (x g) 1).mpr ((pi_mem _).mp e g))

namespace FromPoints
variable {C φ hc} {x : GK k → C.lattice} (hx : C.FromPoints φ hc x)
include hx

theorem crossed (n : ℕ) : (τ).crossed (fun g => (x g).val.val n) := by
  obtain ⟨y,e⟩ := hx n
  rw [funext e]
  exact (τ).boundary_crossed y

theorem cross (g h : G) :
    x (g*h) = x g + scalar p a (φ g)⁻¹ • C.representation g (x h) := by
  apply Subtype.ext
  apply Subtype.ext
  funext n
  change (x (g*h)).val.val n = (x g).val.val n + scalar p a (φ g)⁻¹ •
    γ g ((x h).val.val n)
  rw [scalar_smul]
  exact (hx.crossed n).2 g h

theorem local_mem {W : Type} (places : W → Set (GK k)) (ψ : W → GK k → Indices p a)
    (agree : ∀ v, ∀ g ∈ places v, φ g = ψ v g) : x ∈ C.localTests places ψ := by
  change (fun g => (x g).val) ∈ conditions A places ψ
  intro n
  obtain ⟨y,hy⟩ := hx n
  refine ⟨(hx.crossed n).1,fun v => ⟨y,fun g hg => ?_⟩⟩
  rw [← agree v g hg,scalar_smul]
  exact hy g

theorem quiet (g : G) (good : Quiet A p g) (triv : φ g = 1) : x g = 0 := by
  apply Subtype.ext
  apply Subtype.ext
  funext n
  obtain ⟨y,hy⟩ := hx n
  have h := (r₀).killed (killed A (x g).val n)
  rw [hy g] at h
  change (x g).val.val n = 0
  rw [hy g]
  apply Subtype.ext
  funext i
  have e := congrFun (congrArg Subtype.val h) i
  change (p^n) • ((pointAction A k).act g (y.val ((φ g)⁻¹*i)) - y.val i) = 0 at e
  change (pointAction A k).act g (y.val ((φ g)⁻¹*i)) - y.val i = 0
  rw [triv,inv_one,one_mul] at e ⊢
  exact sub_eq_zero.mpr (good _ n e)

theorem allowed (n : ℕ) :
    (fun g => (x g).val.val n) ∈ Change.allowed A φ hc := by
  obtain ⟨y,e⟩ := hx n
  exact Change.d_allowed A φ hc ⟨y,(funext e).symm⟩

def selmer (hx : C.FromPoints φ hc x) (n : ℕ) : Change.selmer A φ hc n :=
  ⟨⟨_,hx.allowed n⟩,(Change.selmer_iff A φ hc _ n).mpr (fun g => killed A (x g).val n)⟩

theorem digit_selmer (n : ℕ) (g : G) :
    primaryAt A φ hc (hx.selmer n) g = digitAt A (x g).val n := rfl

end FromPoints
end Piece
end QADuality
#print axioms QADuality.Piece.fromTower_spec
#print axioms QADuality.Piece.primitive
#print axioms QADuality.Piece.FromPoints.cross
#print axioms QADuality.Piece.FromPoints.local_mem
#print axioms QADuality.Piece.FromPoints.quiet
#print axioms QADuality.Piece.FromPoints.selmer
