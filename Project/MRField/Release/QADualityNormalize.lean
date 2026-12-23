import MRField.Release.QADualityKummer

/-!
# Primitive representatives modulo torsion on a constituent

Choose the first non-boundary level h+1. The boundary witness at
level h divides indefinitely inside the primary image. Subtract its
successive boundaries from the shifted tower. The resulting tower starts
at zero, is locally a point class and has non-boundary first digit.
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

theorem stable_range (g : G) (y : C.proj.e.range) :
    (Primary.action p τ).act g y.val ∈ C.proj.e.range := by
  obtain ⟨w,hw⟩ := y.prop
  have h := (C.effective.realized φ hc).commutes r₀
  let U := (Primary.action p τ).act g
  refine ⟨U w,?_⟩
  have e : C.proj.e (U w) = U (C.proj.e w) := DFunLike.congr_fun (h g).eq.symm w
  exact e.trans (congrArg U hw)

theorem stable_boundary (g : G) (y : C.proj.e.range) :
    (Primary.action p τ).boundary y.val g ∈ C.proj.e.range :=
  C.proj.e.range.sub_mem (C.stable_range φ hc g y) y.prop

theorem surjective [NumberField k] : Function.Surjective C.proj.operator := by
  have h := ramified p a (pointAction A k) (1 : G →* Indices p a) (IsLocallyConstant.const _)
  exact C.proj.scale.onto_param (Primary.onto h (delta_surj p a A))

theorem divide [NumberField k] (y : C.proj.e.range) :
    ∃ w : ℕ → C.proj.e.range, w 0 = y ∧ ∀ n, D (w (n+1)).val.val = (w n).val.val := by
  obtain ⟨s,hs⟩ := C.surjective.hasRightInverse
  refine ⟨fun n => s^[n] y,rfl,fun n => ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact congrArg (fun v : C.proj.e.range => v.val.val) (hs (s^[n] y))

def Normalizes (x z : G → C.lattice) (h : ℕ) : Prop :=
  ∃ y : ℕ → C.proj.e.range, (∀ n, D (y (n+1)).val.val = (y n).val.val) ∧
    ∀ n g, (z g).val.val n = (x g).val.val (h+n) - (τ).boundary (y n).val.val g

theorem normalize_at [NumberField k] (x : G → C.lattice) {h : ℕ}
    (hx : C.KilledAt φ hc x h) :
    ∃ z : G → C.lattice, C.Normalizes φ hc x z h := by
  obtain ⟨y,ey⟩ := hx
  obtain ⟨w,hw,step⟩ := C.divide y
  let v (g : G) : Y :=
    ⟨fun n => (x g).val.val (h+n) - (τ).boundary (w n).val.val g,
      ⟨by dsimp only; apply sub_eq_zero.mpr; exact (ey g).trans (congrArg (fun u : C.proj.e.range => (τ).boundary u.val.val g) hw.symm),fun n => by
        rw [pi_smul,map_sub,← Nat.add_assoc,transition,
          ← DiscreteAction.boundary_map _ (r₀).stable,step]⟩⟩
  have hv (g : G) : v g ∈ C.lattice := by
    apply (C.range_iff _).mpr
    intro n
    have he : digitAt A (v g) n =
        digitAt A (x g).val (h+n) - (Primary.action p τ).boundary (w n).val g := rfl
    rw [he]
    exact C.proj.e.range.sub_mem ((C.range_iff _).mp (x g).prop _) (C.stable_boundary φ hc _ _)
  exact ⟨fun g => ⟨v g,hv g⟩,w,step,fun _ _ => rfl⟩

namespace Normalizes
variable {C φ hc} {x z : GK k → C.lattice} {h : ℕ} (e : C.Normalizes φ hc x z h)
include e

theorem fromPoints (hx : C.FromPoints φ hc x) : C.FromPoints φ hc z := by
  obtain ⟨w,_,ew⟩ := e
  intro n
  obtain ⟨v,hv⟩ := hx (h+n)
  exact ⟨v - (w n).val.val,fun g => by rw [ew,hv,DiscreteAction.boundary_sub]⟩

theorem killed {n : ℕ} (hz : C.KilledAt φ hc z n) : C.KilledAt φ hc x (h+n) := by
  obtain ⟨w,_,ew⟩ := e
  obtain ⟨v,hv⟩ := hz
  refine ⟨v+w n,fun g => ?_⟩
  have hg := hv g
  rw [ew] at hg
  rw [sub_eq_iff_eq_add.mp hg]
  change _ = (τ).boundary (v.val.val + (w n).val.val) g
  simp only [DiscreteAction.boundary,map_add]
  abel

end Normalizes

theorem normalize [NumberField k] {x : G → C.lattice} (hx : C.FromPoints φ hc x)
    (nz : C.Supported φ hc x) :
    ∃ (h : ℕ) (z : G → C.lattice), C.Normalizes φ hc x z h ∧ C.FromPoints φ hc z ∧
      ¬C.KilledAt φ hc z 1 := by
  let n := Nat.find nz
  have e : ¬C.KilledAt φ hc x n := Nat.find_spec nz
  have hn : n ≠ 0 := fun eq => e (eq.symm ▸ C.killed_zero φ hc x)
  have pre : C.KilledAt φ hc x (n-1) := by
    by_contra hc'
    have le : n ≤ n-1 := Nat.find_min' nz hc'
    omega
  obtain ⟨z,hz⟩ := C.normalize_at φ hc x pre
  refine ⟨n-1,z,hz,hz.fromPoints hx,fun h => e ?_⟩
  simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hz.killed h

end Piece
end QADuality
#print axioms QADuality.Piece.divide
#print axioms QADuality.Piece.normalize_at
#print axioms QADuality.Piece.Normalizes.fromPoints
#print axioms QADuality.Piece.normalize
