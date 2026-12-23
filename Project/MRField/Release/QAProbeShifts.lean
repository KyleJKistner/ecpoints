import MRField.Release.QAProbeOptions

/-! The finite shifts of §5 imply both endpoint normalizations and the
one needed at the anchor z. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6400
namespace QAProbe
open MRField MRField.Sampling MRField.Phase QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Layout MRChecks.Directions MRChecks.Cochains MRChecks.Primitive
open Panel MRField.Orbit MRChecks.Power
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

namespace ReadingPlan
variable (P : ReadingPlan A m t W) (F) (v : Fin 3 → F.Vertex)
    (E : ByOption F) {n d q M : ℕ} (lists : Bool → Fin d → SAV.GK k)

abbrev needed := max P.red.left.depth P.red.right.depth

theorem precision_of_bound {e : ℕ} (depth : P.needed ≤ shiftDepth e) :
    P.precision (recordingDepth l e) := by
  have hl : #W.J ≤ l := by simpa using Finset.card_le_univ W.J
  unfold precision
  unfold needed shiftDepth at depth
  unfold recordingDepth
  omega

variable {P F v E}

theorem Aligned.shifted (L : P.Aligned F v E)
    {z : F.Vertex} (hz : Listed F v z) (i : Fin l)
    {color : Paired A p t n l d} (hcol : recordPair P.marks F n lists z = color)
    (hs : P.red.shift = shifts (QAInterp.code q color i)) (hq : q ≤ n)
    (w : Bool) {a : ℕ} (ha : a ≤ q) :
    normAt F P.z P.ht w (P.red.shift w) P.marks z i a := by
  have h := congrFun (congrArg Prod.fst (congrFun hcol w)) i
  let g := P.marks.τ (F.prime (z i))
  change QAInterp.point A p t m w (F.χ z) g -
    digit (actSign p t w (Character.rotation (layer_order F P.z P.ht z) g)) • P.red.shift w ∈ _
  have eq : Character.rotation (layer_order F P.z P.ht z) g = generator _ := L.rotation hz i
  rw [eq,hs]
  exact weaken _ ha (code_good hq color i w _ h)

theorem Aligned.normalized (L : P.Aligned F v E)
    {z : F.Vertex} (hz : Listed F v z) (i : Fin l)
    {color : Paired A p t n l d} (hcol : recordPair P.marks F n lists z = color)
    (hs : P.red.shift = shifts (QAInterp.code q color i)) (hq : q ≤ n)
    (depth : P.needed ≤ q) : P.Norm F z i :=
  ⟨L.shifted lists hz i hcol hs hq _ ((le_max_left _ _).trans depth),
    L.shifted lists hz i hcol hs hq _ ((le_max_right _ _).trans depth)⟩

variable (P F v)

def Uses (q : ℕ) (color : Paired A p t n l d) : Prop :=
  ∀ i, i = P.z ∨ endsAt W.s.l i ∨ endsAt W.s.r i →
    P.red.shift = shifts (QAInterp.code q color i)

variable {P F v}

theorem Aligned.anchor (L : P.Aligned F v E)
    (sh : P.Uses q (optionPair F E n lists (v 0))) (hq : q ≤ n)
    (depth : P.needed ≤ q) : P.Norm F (v 0) P.z :=
  L.normalized lists (listed_base F v) P.z (L.colour lists (listed_base F v) _)
    (sh _ (.inl rfl)) hq depth

theorem Aligned.edges (L : P.Aligned F v E)
    (sh : P.Uses q (optionPair F E n lists (v 0))) (hq : q ≤ n)
    (depth : P.needed ≤ q) (mono : P.Mono F v lists n) : P.EdgeNorm F v := by
  intro i hi x
  have hp := ends_pad W hi
  let b : Boxes W := (fun _ => x,fun _ => x)
  have he : face F (v 0) (pickAt F v x) {i} = face F (v 0) (alternative F W v b) {i} := by
    funext j
    by_cases hj : j = i
    · subst j; simp [face,alternative,hp,pickAt,b]
    simp [face,hj]
  rw [he]
  have hh : ({i} : Finset (Fin l)) ⊆ W.J := singleton_subset_iff.mpr (pads_in W hp)
  exact L.normalized lists (listed_face F v b _) i
    ((mono b _ hh).trans (L.colour lists (listed_base F v) n)) (sh _ (.inr hi)) hq depth

end ReadingPlan
end QAProbe
#print axioms QAProbe.ReadingPlan.precision_of_bound
#print axioms QAProbe.ReadingPlan.Aligned.shifted
#print axioms QAProbe.ReadingPlan.Aligned.normalized
#print axioms QAProbe.ReadingPlan.Aligned.anchor
#print axioms QAProbe.ReadingPlan.Aligned.edges
