import MRField.Release.QAInterpPanelRetained
import MRField.Release.QAInterpProfileSplit

/-! Removing the other test direction from the support of the old
table. It is unchanged in the proper vertices but may be ramified. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8800
namespace QAInterp.Cut
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d q h₀ b₀ : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event}
  {j : Fin l} {ht : t ≤ m}
  {Y : F.Matrix M} {u v : Fin l → Fin M} {J' : Finset (Fin l)} {side : Bool}
variable (same : ∀ S ⊂ insert j J', F.color (F.corner Y (QAInterp.vertex u v S)) =
    F.color (F.corner Y (QAInterp.vertex u v ∅)))
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "η" => atVertex G₀ u v side
local notation "W" => fun S => F.corner Y (vertex u v S)
local notation "sites" => faceSites F Y u v ∅ D
open MRScout.Lattice MRChecks.Interpolation
variable (many : 2 < #(insert j J'))
    (good : ∀ w ∉ s.S, QACorner.Good.sound A p w.resPrime)
    {N : Type} [AddCommGroup N] {E : AddMonoid.End N}
    {β : DiscreteAction (SAV.GK k) N}
    {P : Type} [AddCommGroup P] [Module (Coeff.O p t) P]
    {Z : QACorner.Facets (Coeff.pi p t) j J' (SAV.GK k) P}
    {scale : Scale (Primary.operator p (Change.D A p t k)) E b₀}
    {read : QACorner.Readings (Coeff.pi p t) P E}
    {hc : IsLocallyConstant (atVertex (matrixGrid F j ht Y) u v side (insert j J'))}
    {lc : IsLocallyConstant (atVertex (matrixGrid F j ht Y) u v side ∅)}
    (prof : QACorner.Profile A (atVertex (matrixGrid F j ht Y) u v side) hc lc Z scale read)
    (act : Carries scale (Primary.action p (Change.model A
      (atVertex (matrixGrid F j ht Y) u v side (insert j J')) hc)) β)
    {st : β.stable E} (X : QACorner.Projection Z st)
    (o : Fin l)
local notation "w₀" => F.prime (Y o (u o))

theorem many_old {ι : Type} [DecidableEq ι] {a : ι} {S : Finset ι}
    (h : 2 < #(insert a S)) : S.Nonempty := by
  by_contra empty
  simp [Finset.not_nonempty_iff_eq_empty.mp empty] at h

include same many good prof act in
theorem removable (marks : Marks k) (other : o ∉ D)
    (ok : Normalized F ht (Y o (u o)) marks)
    (mark : ∀ I ⊆ J', Z.raw (marks.τ w₀) I ∈ multiples (Coeff.pi p t) 1 P) :
    X.Removable (pointAt w₀) := by
  apply removable_constant prof act st X («D» := marks) (w := w₀)
    (good _ (F.outside _)) (many_old many) _ _ ok.1 mark
  · exact unchanged_at same many marks o
      (fun B hb => by simp [vertex,notMem_mono hb other])
  exact not_changed same many o (.inl other)

variable {N' : Type} [AddCommGroup N'] {E' : AddMonoid.End N'}
    {β' : DiscreteAction (SAV.GK k) N'}
    {P' : Type} [AddCommGroup P'] [Module (Coeff.O p t) P']
    {Z' : QACorner.Facets (Coeff.pi p t) j J' (SAV.GK k) P'}
    {st' : β'.stable E'} (X' : QACorner.Projection Z' st')

theorem shrink (left : X.Removable (pointAt w₀)) (right : X'.Removable (pointAt w₀)) :
    X.Shrink X' (reference F j Y u v J' o) (kept F j Y u v J') := by
  refine ⟨reference_sub o,fun w hw off => ?_⟩
  rw [removed hw off]
  exact ⟨left,right⟩

end QAInterp.Cut
#print axioms QAInterp.Cut.many_old
#print axioms QAInterp.Cut.removable
#print axioms QAInterp.Cut.shrink
