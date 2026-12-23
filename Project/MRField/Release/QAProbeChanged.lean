import MRField.Release.QAProbePieceFit
import MRField.Release.QAInterpWorking

/-! Concrete working lattices inside the normalized piece. The
finite-level action and readings are induced on the §5 quotient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
namespace QAProbe.Native
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

open Panel
local notation "G₀" => GK (Arch.number k)

open MRChecks.Power MRChecks.Raw
open MRField.Orbit MRScout.Tower
attribute [local instance 5000] pieceAdd pieceModule


open MRScout.Lattice
namespace Working
variable {R : Type} [AddCommGroup R] {d n M : ℕ} (P : QADuality.Piece A p t)
    (c₀ : P.lattice) (L : Submodule (Coeff.O p t) ↥P.lattice)
    (stable : ∀ g, ∀ z ∈ L, P.representation g z ∈ L)
    (inside : multiples (Coeff.pi p t) d ↥P.lattice ≤ L)
    (ξ : level (workingIndex P L d).operator 1 ≃+ R)
local notation "π" => Coeff.pi p t
local notation "I" => workingIndex P L d
def changed (scale : ℕ) : Working A p t R where
  P := P
  shift := c₀
  h := scale
  U := L
  inc := L.subtype
  inj := Subtype.val_injective
  ρ := subAction P.representation L stable
  stable _ _ := rfl
  depth := d
  inside z := ⟨⟨π^d • z,inside ⟨z,rfl⟩⟩,rfl⟩
  M := (I).space
  δ := (I).operator
  q := workingReadings P L inside
  ξ := ξ

variable (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m) (side : Bool)
    (E : ByOption F) (Y : F.Matrix M) (u v : Fin l → Fin M) (J' : Finset (Fin l))
local notation "G" => matrixGrid F j ht Y
local notation "ψ" => atVertex G u v side (insert j J')
local notation "lc" => signed_lc _ _ _
local notation "inv" => working_invariant P L stable ψ lc d
local notation "carry" => Index.carries I (P.action ψ lc) inv (P.stable ψ lc)
local notation "W₀" => changed P c₀ L stable inside ξ

theorem changed_at (scale : ℕ) :
    (W₀ scale).AtVertex F j ht side Y u v J' ((I).action (P.action ψ lc) inv) := by
  intro g n y
  exact ((carry).out g (P.component (n+d) y.val)).symm.trans
    (congrArg (I).proj (P.component_act ψ lc g (n+d) y.val).symm)

theorem changed_lift (T : PieceTable F j ht E Y u v J' side P c₀ n)
    (mem : ∀ g, ∀ H ⊂ insert j J', T.cut.raw g H ∈ L) :
    Nonempty ((W₀ 0).Realization F j ht side E Y u v J' n) := by
  obtain ⟨Z,rz⟩ := T.cut.on_lattice L stable mem
  exact ⟨⟨T,Z,rz⟩⟩

theorem changed_lift_of_le (T : PieceTable F j ht E Y u v J' side P c₀ n)
    {a : ℕ} (le : T.cut.lattice a ≤ L) :
    Nonempty ((W₀ 0).Realization F j ht side E Y u v J' n) :=
  changed_lift P c₀ L stable inside ξ F j ht side E Y u v J' T
    (fun g H hh => le (T.cut.contains a g H hh))

theorem changed_lift_scaled (T : PieceTable F j ht E Y u v J' side P c₀ n)
    (scale : ℕ) (mem : ∀ g, ∀ H ⊂ insert j J', ∃ y ∈ L, T.cut.raw g H = π^scale • y) :
    Nonempty ((W₀ scale).Realization F j ht side E Y u v J' n) := by
  refine (W₀ scale).of_fit F j ht side E Y u v J' T ?_
  intro H hh g
  obtain ⟨y,hy,e⟩ := mem g H hh
  refine ⟨(⟨y,hy⟩ : L),?_⟩
  rw [(W₀ scale).grid_raw F j ht side Y u v H]
  change diff (shifted G u v (actSign p t side) P.representation (P.values side G u v) c₀)
    ∅ H g = π^(#H+scale) • y
  rw [T.cut.coefficient H hh,Pi.smul_apply,e,pow_add π,mul_smul]

end Working
end QAProbe.Native
#print axioms QAProbe.Native.Working.changed
#print axioms QAProbe.Native.Working.changed_at
#print axioms QAProbe.Native.Working.changed_lift
#print axioms QAProbe.Native.Working.changed_lift_of_le
#print axioms QAProbe.Native.Working.changed_lift_scaled
