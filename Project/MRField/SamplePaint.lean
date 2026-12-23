import MRField.DirectionDigits
import MRField.EnrichedMarks
import MRField.PanelReadout

/-! # One finite color records the local character, two lists, and one shift per direction -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8600
namespace MRField.ChangeLattice
open QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d B q R : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (ht : t ≤ m) (hn : 1 < p^(m+1)) (menu : Fin l → Menu K (p^(m+1)))
open MRScout.Orientation
variable {I : Type} (P : I → Bool → QADuality.Piece A p t)
  (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → Trace A p t)
  (j₀ : Fin l) (ref : F.Vertex) (C₀ : Pointers F ht hn menu)
local notation "V₀" => Sample F hn menu
local notation "u₀" => unmarkAll F hn menu
local notation "τ₀" => traceInertia F ht hn menu C₀
local notation "dc" => QAInterp.width A p l R

theorem positive_shades (A : SAV.AbVar k) (p q : ℕ) [Fact p.Prime] : 0 < shadeCount A p q := by
  have := finite_one A p 0
  have := finite_digits (T := Trace A p 0) (Coeff.pi p 0) q
  apply pow_pos
  exact (Nat.card_pos (α := Dig (Coeff.pi p 0) q (Trace A p 0))).trans_le (digits_bound A p 0 q)

abbrev Ink (A : SAV.AbVar k) (p m t l n R q : ℕ) [Fact p.Prime] (I : Type) :=
  Experiment.Axes.Panel.Color (p^(m+1)) l ×
    (Option I × Paired A p t n l (QAInterp.width A p l R)) ×
    (Fin l → Fin (shadeCount A p q))

theorem ink_finite (A : SAV.AbVar k) (p m t l n R q : ℕ) [Fact p.Prime]
    (I : Type) [Finite I] : Finite (Ink A p m t l n R q I) := by
  have := paired_finite A p t n l (QAInterp.width A p l R)
  unfold Ink
  infer_instance

def shadeOf (m B n q : ℕ) (χ : Character k) (g : SAV.GK k) :=
  match label χ with
  | some w => tone (P w) m B n q χ g
  | none => ⟨0,positive_shades A p q⟩

def stain (B n R q : ℕ) (z : ∀ i, V₀ i) : Ink A p m t l n R q I :=
  (F.color (u₀ z), stamp F j₀ ht ref label value B n (QAInterp.width A p l R) (u₀ z) (τ₀ z),
    fun j => shadeOf P label m B n q (F.χ (u₀ z)) (τ₀ z j))

theorem shift_read (z : ∀ i, V₀ i) {w : I} (hw : label (F.χ (u₀ z)) = some w)
    (B n R q : ℕ) (j : Fin l) :
    (stain F ht hn menu P label value j₀ ref C₀ B n R q z).2.2 j =
      tone (P w) m B n q (F.χ (u₀ z)) (τ₀ z j) := by
  simp only [stain,shadeOf,hw]

theorem stamp_read (B n R q : ℕ) (Z : Sampling.Uniform.Grid (Sample F hn menu) M)
    {E : ByOption F}
    (eq : ∀ j a, E j (plain F hn menu j (Z j a)) = (C₀ j (Z j a)).D)
    (w : Fin l → Fin M) (j : Fin l) (v : F.Vertex) :
    (stain F ht hn menu P label value j₀ ref C₀ B n R q (fun i => Z i (w i))).2.1 =
      byStamp F j ht v E label value B n (QAInterp.width A p l R)
        (F.corner (unmarkGrid F hn menu Z) w) := by
  unfold stain byStamp
  dsimp only
  rw [stamp_eq F j₀ ht ref label value j v]
  apply congrArg (stamp F j ht v label value B n (QAInterp.width A p l R) _)
  funext i
  change _ = (E i (plain F hn menu i (Z i (w i)))).τ _
  rw [eq]
  rfl

end MRField.ChangeLattice
#print axioms MRField.ChangeLattice.positive_shades
#print axioms MRField.ChangeLattice.ink_finite
#print axioms MRField.ChangeLattice.shift_read
#print axioms MRField.ChangeLattice.stamp_read
