import MRField.Release.QAInterpWorking
import MRField.Release.QAInterpReadNormalize

/-! A stable sublattice of the saturated constituent, with its known
index bound. This may be the maximizing representative of §4. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9000
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit SAV MRScout.Lattice MRChecks.Power
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t : ℕ}
    [hp : Fact p.Prime] (P : QADuality.Piece A p t)

structure Working where
  space : Submodule (Coeff.O p t) ↥P.lattice
  stable : ∀ g, ∀ z ∈ space, P.representation g z ∈ space
  loss : ℕ
  inside : multiples (Coeff.pi p t) loss ↥P.lattice ≤ space

namespace Working
variable {P} (L : Working P) (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ)
local notation "π" => Coeff.pi p t

abbrev index := workingIndex P L.space L.loss
abbrev digits := workingReadings P L.space L.inside
abbrev action := L.index.action (P.action φ hc) (working_invariant P L.space L.stable φ hc L.loss)
abbrev rep := subAction P.representation L.space L.stable
abbrev embed := P.lattice.subtype.comp L.space.subtype
abbrev localRule (i : QACorner.Point) := workingRule P L.space φ hc L.loss i

theorem carries : Carries L.index.scale (P.action φ hc) (L.action φ hc) :=
  L.index.carries (P.action φ hc) _ (P.stable φ hc)

theorem commutes : (L.action φ hc).stable L.index.operator :=
  (L.carries φ hc).stable (P.stable φ hc)

theorem complete : L.digits.Complete := working_complete P L.space L.inside

theorem surjective : Function.Surjective L.index.operator :=
  L.index.scale.onto_param P.surjective

omit [NumberField k] in
theorem regular : MRChecks.Power.regular π (↥L.space) :=
  Scaled.regular_sub L.space.subtype P.regular Subtype.val_injective

theorem return_value (n : ℕ) (x : L.space) :
    L.index.restore (L.digits.value n x) = P.component n x.val :=
  P.component_pow n L.loss x.val

theorem at_twist (g : GK k) (n : ℕ) (x : L.space) :
    L.digits.value n (scalar p t (φ g)⁻¹ • L.rep g x) =
      (L.action φ hc).act g (L.digits.value n x) :=
  (congrArg L.index.proj (P.component_act φ hc g (n+L.loss) x.val)).trans
    ((L.carries φ hc).out _ _)

theorem selected (i : QACorner.Point) :
    localPoint L.embed (QACorner.Point.map k i) φ ≤
      L.digits.condition (L.localRule φ hc i) :=
  working_selected P L.space L.inside φ hc i

def scaled (x : GK k → P.lattice) : GK k → L.space :=
  fun g => ⟨π^L.loss • x g,L.inside ⟨x g,rfl⟩⟩

theorem gain (x : GK k → P.lattice) (g : GK k) (n : ℕ) :
    L.index.restore (L.digits.value (n+L.loss) (L.scaled x g)) = P.component n (x g) := by
  rw [L.return_value]
  exact ((componentReadings P).scale (n+L.loss) L.loss (x g)).trans
    (P.component_pow n L.loss (x g))

theorem retained {x : GK k → P.lattice} (nz : ¬P.KilledAt φ hc x 1) :
    L.digits.value (L.loss+1) ∘ L.scaled x ∉ (L.action φ hc).boundaries := by
  rintro ⟨y,hy⟩
  apply nz
  apply (P.killed_iff φ hc x 1).mpr
  refine ⟨L.index.restore y,funext fun g => ?_⟩
  rw [Nat.add_comm L.loss 1] at hy
  exact ((L.carries φ hc).back_boundary y g).symm.trans
    ((congrArg L.index.restore (congrFun hy g)).trans (L.gain x g 1))

theorem scaled_point {x : GK k → P.lattice} (hx : P.FromPoints φ hc x) :
    P.FromPoints φ hc (fun g => (L.scaled x g).val) := by
  intro n
  obtain ⟨y,hy⟩ := hx n
  refine ⟨(Change.D A p t k ^ L.loss) y,fun g => ?_⟩
  rw [DiscreteAction.boundary_map _
    ((ramified p t (pointAction A k) φ hc).stable.pow _),← hy]
  exact (congrArg (fun z : QADuality.Tors A p t k => z.val)
    (QADuality.Trace.digit_pow A (x g).val n L.loss)).trans
    (Primary.unwrap_pow p (Change.D A p t k) L.loss (QADuality.Trace.digitAt A (x g).val n))

theorem restored_equation {x z : GK k → L.space} {n h : ℕ} {g : GK k} {v : L.index.space}
    (e : L.digits.value n (z g) = L.digits.value (h+n) (x g) -
      (L.action φ hc).boundary v g) :
    P.component n (z g).val = P.component (h+n) (x g).val -
      (P.action φ hc).boundary (L.index.restore v) g := by
  refine (L.return_value n _).symm.trans ((congrArg L.index.restore e).trans ?_)
  exact (map_sub _ _ _).trans (congrArg₂ (· - ·) (L.return_value (h+n) _)
    ((L.carries φ hc).back_boundary v g))

theorem reduced_point {x z : GK k → L.space}
    (hx : P.FromPoints φ hc (fun g => (x g).val)) {h : ℕ}
    (rel : LatticeDigits.Reduces L.digits (L.action φ hc) x z h) :
    P.FromPoints φ hc (fun g => (z g).val) := by
  obtain ⟨w,step,hw⟩ := rel
  have norm : P.Normalizes φ hc (fun g => (x g).val) (fun g => (z g).val) h := by
    refine ⟨fun n => L.index.restore (w n),fun n => ?_,fun n g => ?_⟩
    · exact congrArg (fun a : P.proj.e.range => a.val.val)
        ((L.index.scale.reverse (w (n+1))).symm.trans (congrArg L.index.restore (step n)))
    have e := L.restored_equation φ hc (x := x) (z := z) (g := g) (h := h) (n := n) (hw n g)
    refine (congrArg (fun a : P.proj.e.range => a.val.val) e).trans ?_
    exact congrArg (fun a => (x g).val.val.val (h+n) - (a - (L.index.restore (w n)).val.val))
      (P.action_val φ hc g _)
  exact norm.fromPoints hx

end Working
end QAInterp
#print axioms QAInterp.Working.carries
#print axioms QAInterp.Working.complete
#print axioms QAInterp.Working.at_twist
#print axioms QAInterp.Working.selected
#print axioms QAInterp.Working.retained
#print axioms QAInterp.Working.scaled_point
#print axioms QAInterp.Working.reduced_point
