import MRField.Release.QAInterpSamplePair
import MRField.Release.QACornerRows
import MRField.Release.QACornerTwoOptions

/-! One punctured stain suffices on the lower box, on the box
obtained by changing a further option, and for the row colors.
The upper vertex is never tested. -/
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
local notation "keep" => Function.update v j (u j)

include eq rule clean limited ok apart tag in
theorem old_produce (same : ∀ S ⊆ J', st (atZ S) = st low)
    (out : j ∉ J') (prec : #D ≤ n) (a₀ : Fin (shadeCount A p q)) :
    ∀ side, Nonempty (ScaledTable F j ht E Y₀ u keep J' side (P w side)
      (offset (P w) q a₀ side) B n) := by
  refine produce F ht hn menu P label value j₀ ref C₀ Z eq apart u keep v₀
    rule clean limited ok tag ?_ out prec a₀
  intro S hs
  have er : S.erase j ⊆ J' := fun i hi =>
    (mem_insert.mp ((Finset.ssubset_iff_subset_ne.mp hs).1
      (mem_erase.mp hi).2)).resolve_left (mem_erase.mp hi).1
  have eq' : QAInterp.vertex u keep S = QAInterp.vertex u v (S.erase j) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [QAInterp.vertex]
    simp [QAInterp.vertex,hi]
  rw [eq']
  exact same _ er

include apart in
theorem rows (same : ∀ S ⊂ D, st (atZ S) = st low)
    (size : 2 < #D) (change : ∀ i ∈ D, u i ≠ v i) :
    QACorner.Rows.Colors F Y₀ u v j J' ∧ QACorner.Rows.Distinct F Y₀ u v j J' := by
  refine ⟨⟨size,?_⟩,apart,change⟩
  intro H h S hs T ht'
  exact congrArg Prod.fst ((same S (Finset.ssubset_of_subset_of_ssubset hs h)).trans
    (same T (Finset.ssubset_of_subset_of_ssubset ht' h)).symm)

variable (o : Fin l)
    (same : ∀ S ⊂ insert j (insert o J'),
      stain F ht hn menu P label value j₀ ref C₀ B n R q
        (fun i => Z i (QAInterp.vertex u v S i)) =
      stain F ht hn menu P label value j₀ ref C₀ B n R q (fun i => Z i (u i)))
    (out : j ∉ insert o J') (extra : o ∉ J')
local notation "u₁" => Function.update u o (v o)
local notation "low₁" => (fun i => Z i (u₁ i))
local notation "atZ₁" => fun S => fun i => Z i (QAInterp.vertex u₁ v S i)
local notation "D₀" => insert j (insert o J')

include same out extra in
theorem switched (S : Finset (Fin l)) (hs : S ⊂ D) :
    st (atZ₁ S) = st low := by
  have ne : j ≠ o := fun he => out (he.symm ▸ mem_insert_self o J')
  have sub : insert o S ⊂ D₀ := by
    rw [insert_comm j o]
    refine ⟨insert_subset_insert _ hs.1,fun rev => hs.2 ?_⟩
    intro a ha
    exact (mem_insert.mp (rev (mem_insert_of_mem ha))).resolve_left (by
      intro he
      subst a
      exact (mem_insert.mp ha).elim (fun e => ne e.symm) extra)
  have eq' : QAInterp.vertex u₁ v S = QAInterp.vertex u v (insert o S) := by
    funext i
    by_cases hi : i = o
    · subst i
      simp [QAInterp.vertex]
    simp [QAInterp.vertex,hi]
  change st (fun i => Z i (QAInterp.vertex u₁ v S i)) = _
  rw [eq']
  exact same _ sub

include same out extra tag in
theorem shift_data :
    label (F.χ (unmarkAll F hn menu low₁)) = some w ∧
    (st low₁).2.2 j = (st low).2.2 j ∧
    (∀ S ⊂ D, st (atZ₁ S) = st low₁) := by
  have h := switched F ht hn menu P label value j₀ ref C₀ Z u v o same out extra
  have h₀ : st low₁ = st low := by
    have e : atZ₁ ∅ = low₁ := by funext i; simp [QAInterp.vertex]
    exact (congrArg st e.symm).trans (h ∅ ⟨empty_subset _,fun s => notMem_empty j (s (mem_insert_self _ _))⟩)
  exact ⟨(congrArg (fun z => z.2.1.1) h₀).trans tag,congrArg (fun z => z.2.2 j) h₀,
    fun S hs => (h S hs).trans h₀.symm⟩

include eq rule clean limited ok apart tag same out extra in
theorem split_produce (prec : #D₀ ≤ n) :
    ∀ side,
      Nonempty (ScaledTable F j ht E Y₀ u keep (insert o J') side (P w side)
        (offset (P w) q ((st low).2.2 j) side) B n) ∧
      Nonempty (ScaledTable F j ht E Y₀ u₁ v J' side (P w side)
        (offset (P w) q ((st low).2.2 j) side) B n) := by
  obtain ⟨tag₁,_,same₁⟩ := shift_data F ht hn menu P label value j₀ ref C₀ Z u v
    tag o same out extra
  have prec₁ : #D ≤ n := (card_le_card (insert_subset_insert j (subset_insert o J'))).trans prec
  have out₁ : j ∉ J' := notMem_mono (subset_insert o J') out
  intro side
  refine ⟨old_produce F ht hn menu P label value j₀ ref C₀ Z eq apart u v v₀
    rule clean limited ok tag ?_ out prec _ side,produce F ht hn menu P label value j₀ ref C₀ Z
      eq apart u₁ v v₀ rule clean limited ok tag₁ same₁ out₁ prec₁ _ side⟩
  exact fun S hs => same S (Finset.ssubset_of_subset_of_ssubset hs (ssubset_insert out))

end QAInterp.Sampled
#print axioms QAInterp.Sampled.split_produce
#print axioms QAInterp.Sampled.old_produce
#print axioms QAInterp.Sampled.rows
#print axioms QAInterp.Sampled.switched
#print axioms QAInterp.Sampled.shift_data
