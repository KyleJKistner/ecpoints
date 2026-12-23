import MRField.Release.QAInterpSampleMarks

/-! A single comparison vertex for both signs of every sampled box.
The comparison vertex can lie anywhere in the panel, including
outside the set of sampled columns. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8600
namespace QAInterp.Sampled
open QAInterp
attribute [local instance 5000] pieceAdd pieceModule
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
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
open MRScout.Orientation MRField.ChangeLattice MRField.Arrays
variable {I : Type} (P : I → Bool → QADuality.Piece A p t)
  (label : Character k → Option I) (value : Character k → Bool → SAV.GK k → Trace A p t)
  (j₀ : Fin l) (ref : F.Vertex) (C₀ : Pointers F ht hn menu)
local notation "π" => Coeff.pi p t

variable (Z : Sampling.Uniform.Grid (Sample F hn menu) M) {E : ByOption F}
    (eq : ∀ i a, E i (plain F hn menu i (Z i a)) = (C₀ i (Z i a)).D)
    (apart : ∀ i, Function.Injective (F.prime ∘ unmarkGrid F hn menu Z i))
    {j : Fin l} (u : Fin l → Fin M) (v : Fin l → Fin M) {J' : Finset (Fin l)} {w : I}
local notation "Y₀" => unmarkGrid F hn menu Z
local notation "low" => (fun i => Z i (u i))
local notation "χ₀" => F.χ (unmarkAll F hn menu low)
local notation "mark" => sampleMark F ht hn menu C₀
local notation "τ" => atMarks (patch (tameMarks k) F E Y₀) F Y₀
local notation "st" => stain F ht hn menu P label value j₀ ref C₀ B n R q

local notation "atZ" => fun S => fun i => Z i (QAInterp.vertex u v S i)
local notation "D" => insert j J'
variable (v₀ : F.Vertex)
    (rule : LabelRule P label value m)
    (clean : ∀ v ∉ s.S, Ambient.Good A p v.resPrime)
    (limited : Ambient.limited A p t (m+1) B R (F.χ v₀))
    (ok : NormalOptions F ht E)
    (tag : label (F.χ (unmarkAll F hn menu (fun i => Z i (u i)))) = some w)
    (same : ∀ S ⊂ insert j J',
      stain F ht hn menu P label value j₀ ref C₀ B n R q
        (fun i => Z i (QAInterp.vertex u v S i)) =
      stain F ht hn menu P label value j₀ ref C₀ B n R q (fun i => Z i (u i)))
    (out : j ∉ J') (prec : #(insert j J') ≤ n)

include eq rule clean limited ok apart tag same out prec in
theorem produce (a₀ : Fin (shadeCount A p q)) :
    ∀ side, Nonempty (ScaledTable F j ht E Y₀ u v J' side (P w side)
      (offset (P w) q a₀ side) B n) := by
  have empty : atZ ∅ = low := by
    funext i
    simp [QAInterp.vertex]
  have tag' : label (F.χ (unmarkAll F hn menu (atZ ∅))) = some w := by
    rw [empty]
    exact tag
  have same' (S : Finset (Fin l)) (hs : S ⊂ D) : st (atZ S) = st (atZ ∅) :=
    (same _ hs).trans (congrArg st empty.symm)
  have L := uniform_stain F ht hn menu P label value j₀ ref C₀ Z eq apart tag' same'
  intro side
  exact scaled_table F j ht E Y₀ u v J' side (P w side) _ ref _ clean limited ok apart out prec
    (fun S h => rule.active _ w (L.same S h) side)
    (fun H h => L.reads rule side H h)

variable (a₀ : Fin (shadeCount A p q))
    (shade : a₀ = (stain F ht hn menu P label value j₀ ref C₀ B n R q
      (fun i => Z i (u i))).2.2 j)
local notation "g₀" => mark j (Z j (u j))
local notation "g₁" => mark j (Z j (v j))

include eq apart tag shade in
theorem marks (side : Bool)
    (T : ScaledTable F j ht E Y₀ u v J' side (P w side) (offset (P w) q a₀ side) B n) :
    ∃ r : Dig π n ↥(P w side).lattice,
      T.cut.Marked j (u j) g₀ r ∧ T.cut.Marked j (v j) g₁ r ∧
      offset (P w) q a₀ side = multiplier p t side • representative (truncate q r) :=
  ⟨_,marked F ht hn menu C₀ Z eq apart u T j (u j),
    marked F ht hn menu C₀ Z eq apart u T j (v j),
    (congrArg (fun a => offset (P w) q a side) shade).trans
      (normalized F ht hn menu P label value j₀ ref C₀ Z u tag j side)⟩

end QAInterp.Sampled
#print axioms QAInterp.Sampled.produce
#print axioms QAInterp.Sampled.marks
