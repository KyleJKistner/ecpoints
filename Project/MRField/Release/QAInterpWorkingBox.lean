import MRField.Release.QAInterpWorkingPair

/-! The paired detection lists and proper tables for a whole box or
a punctured box. No reading at the missing corner enters Punctured. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8600
namespace QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (E : ByOption F) (Y : F.Matrix M)
  (B : WorkingPair A p t)
namespace WorkingPair
local notation "π" => Coeff.pi p t
local notation "G₀" => matrixGrid F j ht Y
local notation "D₀" => patch (tameMarks k) F E Y
local notation "τ" => atMarks D₀ F Y
local notation "χ₀" => fun w => F.χ (F.corner Y w)

structure Box (n d : ℕ) : Prop where
  apart : ∀ i, Function.Injective (F.prime ∘ Y i)
  valid : ∀ w, B.Usable m d (χ₀ w)
  same : ∀ u v,
    F.record (B.paint F j ht ref E n d) (F.corner Y u) =
    F.record (B.paint F j ht ref E n d) (F.corner Y v)

variable (u v : Fin l → Fin M) (J' : Finset (Fin l))
local notation "D" => insert j J'
local notation "w₀" => vertex u v ∅

structure Punctured (n d : ℕ) : Prop where
  apart : ∀ i, Function.Injective (F.prime ∘ Y i)
  out : j ∉ J'
  prec : #D ≤ n
  origin : B.Small m d (χ₀ w₀)
  active : ∀ S ⊂ D, ∀ b, (B.piece b).Active m b (χ₀ (vertex u v S))
  same : ∀ S ⊂ D,
    F.record (B.paint F j ht ref E n d) (F.corner Y (vertex u v S)) =
    F.record (B.paint F j ht ref E n d) (F.corner Y w₀)

variable {F j ht ref E Y B u v J'} (reserve : exceptions A p ⊆ s.S)
  (ok : NormalOptions F ht E) (side : Bool) (c₀ : (B.lat side).space)
local notation "L₀" => B.lat side
local notation "X" => Working.values (B.lat side) side G₀ u v

namespace Punctured
variable (R : B.Punctured F j ht ref E Y u v J' n d)
include R

theorem local_colors (S T : Finset (Fin l)) (hs : S ⊂ D) (ht' : T ⊂ D) :
    F.color (F.corner Y (vertex u v S)) = F.color (F.corner Y (vertex u v T)) :=
  congrArg Prod.fst ((R.same S hs).trans (R.same T ht').symm)

theorem mono (H : Finset (Fin l)) (hh : H ⊂ D) :
    QAInterp.Mono π τ ((L₀).list F j ht ref side d) u v H X n := by
  intro S hs T ht'
  exact B.decode F j ht ref E Y R.apart
    (congrArg Prod.snd ((R.same S (Finset.ssubset_of_subset_of_ssubset hs hh)).trans
      (R.same T (Finset.ssubset_of_subset_of_ssubset ht' hh)).symm)) side

include reserve ok in
theorem table : Nonempty ((L₀).Table F j ht E Y u v J' side c₀ n) :=
  (L₀).table_exists F j ht E Y u v J' side c₀ ref reserve
    (B.size F j ht _ R.origin side) ok R.apart R.out R.prec
    (fun S hs => R.active S hs side) (R.mono side)

end Punctured

namespace Box
variable (R : B.Box F j ht ref E Y n d)
include R

theorem lower (u v : Fin l → Fin M) (J' : Finset (Fin l))
    (out : j ∉ J') (prec : #(insert j J') ≤ n) :
    B.Punctured F j ht ref E Y u v J' n d :=
  ⟨R.apart,out,prec,(R.valid _).2,fun _ _ => (R.valid _).1,fun _ _ => R.same _ _⟩

theorem local_colors (u v : Fin l → Fin M) :
    F.color (F.corner Y u) = F.color (F.corner Y v) :=
  congrArg Prod.fst (R.same u v)

theorem mono (u v : Fin l → Fin M) (H : Finset (Fin l)) :
    QAInterp.Mono π τ ((L₀).list F j ht ref side d) u v H
      ((L₀).values side G₀ u v) n :=
  fun _ _ _ _ => B.decode F j ht ref E Y R.apart (congrArg Prod.snd (R.same _ _)) side

include reserve ok in
theorem integral (u v : Fin l → Fin M) (U H : Finset (Fin l))
    (prec : #(U ∪ H) ≤ n) (dis : Disjoint U H) :
    let x := shifted G₀ u v (actSign p t side) (L₀).rep ((L₀).values side G₀ u v) c₀
    ∃ y : Finset (Fin l) → SAV.GK k → (L₀).space, ∀ S ⊆ H,
      diff x U S = π^#S • y S ∧ eval π y S = x (U ∪ S) := by
  have quiet := panel_quiet A D₀ F ((contains_bad A p).trans reserve)
  have bound := B.size F j ht _ (R.valid u).2 side
  exact face_poly G₀ u v (actSign p t side) (L₀).rep ((L₀).commonTests F j ht ref side)
    (awayTests D₀ F) τ ((L₀).list F j ht ref side d) (U ∪ H)
    ((L₀).values side G₀ u v) (L₀).regular
    ((L₀).patched_list F j ht ref side E Y reserve bound ok) prec (R.mono side u v _)
    (fun S _ => (L₀).good side G₀ u v (fixedRegion F) (fixedTwist F j ht ref side)
      (awayTests D₀ F) τ S ((R.valid (vertex u v S)).1 side)
      (local_everywhere F j ht ref side D₀ quiet Y R.apart u v S))
    c₀ U H (Finset.Subset.refl _) dis

end Box
end WorkingPair
end QAInterp
#print axioms QAInterp.WorkingPair.Punctured.local_colors
#print axioms QAInterp.WorkingPair.Punctured.mono
#print axioms QAInterp.WorkingPair.Punctured.table
#print axioms QAInterp.WorkingPair.Box.lower
#print axioms QAInterp.WorkingPair.Box.local_colors
#print axioms QAInterp.WorkingPair.Box.mono
#print axioms QAInterp.WorkingPair.Box.integral
