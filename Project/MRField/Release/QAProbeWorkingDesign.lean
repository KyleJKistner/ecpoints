import MRField.Release.QAProbeWorkingCodes

/-! The two normalized old sheets on a panel, with independent
lattice changes. The only faces used by the coefficient test are
proper faces. An enlargement need only supply the extra coefficients. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 9000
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

open MRChecks.Interpolation

structure Sheets (S : Shape A m t W) where
  left : Transport S.left
  right : Transport S.right

namespace Sheets
variable {S : Shape A m t W} (T : Sheets S)
    (F : r.Panel e.event) (E : ByOption F) (u v : F.Vertex)
    {M n q d : ℕ}

abbrev X := T.left.column F S.z S.ht S.sign
abbrev Y := T.right.column F S.z S.ht (!S.sign)

def design : Design F W :=
  { z := S.z, o := S.o, z_out := S.z_out, o_out := S.o_out, diff := S.diff, marks := E
    val := fun u v g I => ((T.X F).coeff u v g I,(T.Y F).coeff u v g I)
    agree := fun u v w g I same =>
      Prod.ext ((T.X F).agree u v I w g same) ((T.Y F).agree u v I w g same) }

local notation "D" => T.design F E

theorem sites_extra :
    (D).sites (face F u v {S.o}) v = (D).sites u v :=
  by
    ext w
    refine or_congr Iff.rfl (or_congr ?_ Iff.rfl)
    constructor <;> rintro ⟨j,hj,ho,e⟩
    · exact ⟨j,hj,ho,by rw [Panel.face,ite_eq_right (show j ∉ ({S.o} : Finset (Fin l)) from fun hm => ho (mem_singleton.mp hm))] at e; exact e⟩
    exact ⟨j,hj,ho,by rw [Panel.face,ite_eq_right (show j ∉ ({S.o} : Finset (Fin l)) from fun hm => ho (mem_singleton.mp hm))]; exact e⟩

def Fits (I : Finset (Fin l)) : Prop := (T.X F).Fits u v I ∧ (T.Y F).Fits u v I

def Extra : Prop := ∀ I ⊆ W.J, T.Fits F u v (insert S.o I)

structure Enlargement where
  w : F.Vertex
  same : ∀ i ∈ W.J, w i = v i
  other : F.prime (w S.o) ≠ F.prime (u S.o)
  fit : T.Extra F u w

theorem displaced (fit : T.Extra F u v) (g : G₀) (I : Finset (Fin l)) (hi : I ⊆ W.J) :
    (D).val (face F u v {S.o}) v g I = (D).val u v g I := by
  have ho : S.o ∉ I := fun h => S.o_out (hi h)
  exact Prod.ext ((T.X F).extra u v I ho (fit I hi).1 g)
    ((T.Y F).extra u v I ho (fit I hi).2 g)

theorem extra (fit : T.Extra F u v) :
    (D).reading (face F u v {S.o}) v = (D).reading u v := by
  rw [Design.reading,Design.reading,T.sites_extra F E u v]
  apply primitive_eq
  exact T.displaced F E u v fit

structure Bounds (q : ℕ) : Prop where
  lb : T.left.depth ≤ q
  lh : S.left.h ≤ 2*q
  rb : T.right.depth ≤ q
  rh : S.right.h ≤ 2*q

def Normal (n q : ℕ) (u : F.Vertex) (a : Fin l) : Prop :=
  T.left.Normal F E S.sign n q u a ∧ T.right.Normal F E (!S.sign) n q u a

def Selected (P : WorkingPair A p t) (w : PieceCode P.piece (shiftDepth q)) : Prop :=
  T.left.Selected P w S.sign ∧ T.right.Selected P w (!S.sign)

end Sheets
end QAProbe.Native
#print axioms QAProbe.Native.Sheets.design
#print axioms QAProbe.Native.Sheets.displaced
#print axioms QAProbe.Native.Sheets.extra
