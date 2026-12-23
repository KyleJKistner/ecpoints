import MRField.Release.QADualityDigits

/-!
# Cocycles for the actual action used in the paired lattice construction

Pass from the grid lattice to the primary image, with the rotation in
force. The non-boundary assertion at the first digit implies primitive
nonvanishing at all finite levels, even against boundaries of arbitrary
elements of the divisible summand.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 310000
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
local notation "σ" => Primary.action p τ
local notation "U" => C.proj.operator

def action : DiscreteAction G C.proj.e.range :=
  C.proj.action _ ((C.effective.realized φ hc).commutes r₀)

theorem carries : Carries C.proj.scale σ (C.action φ hc) :=
  C.proj.carries _ ((C.effective.realized φ hc).commutes r₀)

theorem stable : (C.action φ hc).stable U :=
  (C.carries φ hc).stable (Primary.stable p (r₀).stable)

theorem action_val (g : G) (x : C.proj.e.range) :
    ((C.action φ hc).act g x).val.val = (τ).act g x.val.val :=
  congrArg Subtype.val ((C.carries φ hc).back g x)

theorem component_act (g : G) (n : ℕ) (x : C.lattice) :
    C.component n (scalar p a (φ g)⁻¹ • C.representation g x) =
      (C.action φ hc).act g (C.component n x) := by
  apply Subtype.ext
  apply Subtype.ext
  refine Eq.trans ?_ (C.action_val φ hc g _).symm
  change scalar p a (φ g)⁻¹ • γ g (x.val.val n) = (τ).act g (x.val.val n)
  rw [scalar_smul]
  rfl

theorem killed_iff (x : G → C.lattice) (n : ℕ) :
    C.KilledAt φ hc x n ↔ (fun g => C.component n (x g)) ∈ (C.action φ hc).boundaries := by
  constructor
  · rintro ⟨y,e⟩
    refine ⟨y,funext fun g => Subtype.ext (Subtype.ext ?_)⟩
    refine Eq.trans ?_ (e g).symm
    exact congrArg (· - y.val.val) (C.action_val φ hc g y)
  · rintro ⟨y,e⟩
    refine ⟨y,fun g => ?_⟩
    refine (congrArg (fun z : C.proj.e.range => z.val.val) (congrFun e g).symm).trans ?_
    exact congrArg (· - y.val.val) (C.action_val φ hc g y)

private theorem allLevels {M : Type} [AddCommGroup M]
    {op : AddMonoid.End M} {act : DiscreteAction G M} (hs : act.stable op)
    (z : ℕ → G → M) (ht : ∀ n g, (op^n) (z (1+n) g) = z 1 g)
    (h : z 1 ∉ act.boundaries) {n b : ℕ} (lt : b < n) :
    (fun g => (op^b) (z n g)) ∉ act.boundaries := by
  rintro ⟨y,e⟩
  apply h
  refine ⟨(op^(n-(b+1))) y,funext fun g => ?_⟩
  rw [DiscreteAction.boundary_map _ (hs.pow _),e]
  change (op^(n-(b+1))) ((op^b) (z n g)) = z 1 g
  rw [← end_mul,← pow_add,show n-(b+1)+b = n-1 by omega]
  have hpow := ht (n-1) g
  rw [show 1+(n-1) = n by omega] at hpow
  exact hpow

theorem primitive_all (x : G → C.lattice) (h : ¬C.KilledAt φ hc x 1) {n b : ℕ}
    (lt : b < n) :
    (fun g => (U^b) (C.component n (x g))) ∉ (C.action φ hc).boundaries :=
  allLevels (M := ↥C.proj.e.range) (C.stable φ hc) (fun m g => C.component m (x g))
    (fun m g => C.component_pow 1 m (x g)) (mt (C.killed_iff φ hc x 1).mpr h) lt

namespace FromPoints
variable {C φ hc} {x : GK k → C.lattice} (hx : C.FromPoints φ hc x)

include hx in
theorem crosses (n : ℕ) :
    (level.action n (C.stable φ hc)).crossed (fun g => C.toLevel n (x g)) := by
  refine ⟨?_,fun g t => Subtype.ext ?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (hx.crossed n).1 g] with t ht
    exact Subtype.ext (Subtype.ext (Subtype.ext ht))
  · change C.component n (x (g*t)) = C.component n (x g) + (C.action φ hc).act g (C.component n (x t))
    exact (congrArg (C.component n) (hx.cross g t)).trans
      ((map_add (C.component n) _ _).trans (congrArg (C.component n (x g) + ·)
        (C.component_act φ hc g n (x t))))

end FromPoints
end Piece
end QADuality
#print axioms QADuality.Piece.component_act
#print axioms QADuality.Piece.killed_iff
#print axioms QADuality.Piece.primitive_all
#print axioms QADuality.Piece.FromPoints.crosses
