import MRField.Release.QAInterpComponents
import MRField.Release.QAInterpLocalFaces
import MRField.Release.QACornerWitness

/-! From the local point equations of the proper vertices to the actual
finite Kummer tests. The reading on a changed lattice can lose digits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField Orbit MRScout.Lattice SAV
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {A : AbVar k} {p t : ℕ}
    [hp : Fact p.Prime] (P : QADuality.Piece A p t)
local notation "π" => Coeff.pi p t

theorem component_complete : (componentReadings P).Complete := by
  intro y h0 hstep
  let x : Trace A p t := ⟨fun i => (y i).val.val,by
    refine ⟨congrArg (fun z : P.proj.e.range => z.val.val) h0,fun i => ?_⟩
    rw [pi_smul]
    exact congrArg (fun z : P.proj.e.range => z.val.val) (hstep i)⟩
  have ht : x ∈ P.lattice := (P.range_iff _).mpr fun i => (y i).prop
  exact ⟨⟨x,ht⟩,fun _ => Subtype.ext (Subtype.ext rfl)⟩

variable {U N : Type} [AddCommGroup U] [Module (Coeff.O p t) U] [AddCommGroup N]
    (f : U →ₗ[Coeff.O p t] Trace A p t)
    (φ : GK k →* Indices p t) (hc : IsLocallyConstant φ) (i : QACorner.Point)
local notation "τ" => QACorner.Point.map k i
local notation "rule" => QACorner.Kummer.rule A φ hc i
local notation "ram" => ramified p t (pointAction A k) φ hc
local notation "sc" => P.proj.scale

theorem localPoint_selected {x : QACorner.Point.group k i → U}
    (hx : x ∈ localPoint f τ φ) (n : ℕ) :
    (fun g => (f (x g)).val n) ∈ (rule).test := by
  obtain ⟨y,hy⟩ := hx n
  have he : (fun g => (f (x g)).val n) = ((Change.model A φ hc).boundary y) ∘ τ := by
    funext g
    rw [hy g,scalar_smul]
    rfl
  rw [he]
  exact QACorner.Kummer.of_allowed A φ hc i (Change.d_allowed A φ hc ⟨y,rfl⟩)

variable {F : AddMonoid.End N} (q : QACorner.Readings (Coeff.pi p t) U F)
    (u : P.proj.e.range →+ N) (comm : ∀ x, u (P.proj.operator x) = F (u x))
    (sub : U →ₗ[Coeff.O p t] ↥P.lattice)

theorem component_through {b : ℕ}
    (eq : ∀ n x, u (P.component (n+b) (sub x)) = q.value n x) :
    localPoint (P.lattice.subtype.comp sub) τ φ ≤
      q.condition ((rule).through ram sc u comm) := by
  intro x hx n
  let z := fun g => QADuality.Trace.digitAt A (sub (x g)).val (n+b+P.l)
  have h : (AddCommGroup.primaryComponent (Change.fibre A p t k) p).subtype ∘ z ∈
      (rule).test :=
    localPoint_selected _ φ hc i hx (n+b+P.l)
  have kill (g) : (QADuality.param A p t k ^ (n+b+P.l)) (z g) = 0 :=
    QADuality.Trace.digit_killed A _ _
  have e : q.value n ∘ x = u ∘ (sc).out ∘ z := by
    funext g
    exact ((congrArg u (((sc).turn (P.component (n+b+P.l) (sub (x g)))).trans
      (P.component_pow (n+b) P.l _))).trans (eq _ _)).symm
  rw [e]
  exact (rule).through_mem ram sc u comm h kill

def componentRule : QACorner.LocalRule P.proj.operator (QACorner.Point.group k i) :=
  (rule).through ram sc (AddMonoidHom.id _) (fun _ => rfl)

theorem localPoint_component :
    localPoint P.lattice.subtype τ φ ≤ (componentReadings P).condition (componentRule P φ hc i) :=
  component_through P φ hc i (componentReadings P) (AddMonoidHom.id _)
    (fun _ => rfl) LinearMap.id (b := 0) (fun _ _ => rfl)

end QAInterp
#print axioms QAInterp.component_complete
#print axioms QAInterp.localPoint_selected
#print axioms QAInterp.component_through
#print axioms QAInterp.localPoint_component
