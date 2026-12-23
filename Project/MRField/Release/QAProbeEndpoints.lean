import MRField.Release.QAProbeRealize
import MRField.Release.QAProbeMarkDepth

/-! The two start conditions for the commutator strings. The hypotheses
on the shifts concern only the selected singleton edges. -/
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
open Panel
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)

namespace Panel
variable (F W) (v : Fin 3 → F.Vertex)

def Apart : Prop := ∀ i ∈ W.s.pads, Function.Injective fun b => F.prime (v b i)

abbrev pickAt (x : Bool) (i : Fin l) := if x then v 2 i else v 1 i

theorem apart_old (h : Apart F W v) {i : Fin l} (hi : i ∈ W.s.pads) (x : Bool) :
    F.prime (v 0 i) ≠ F.prime (pickAt F v x i) := by
  cases x <;> intro e <;> have hh := h i hi e <;> contradiction

theorem apart_new (h : Apart F W v) {i : Fin l} (hi : i ∈ W.s.pads)
    {x y : Bool} (he : x ≠ y) :
    F.prime (pickAt F v x i) ≠ F.prime (pickAt F v y i) := by
  cases x <;> cases y <;> first | contradiction | intro e; have hh := h i hi e; contradiction

theorem ends_pad {i : Fin l} (h : endsAt W.s.l i ∨ endsAt W.s.r i) : i ∈ W.s.pads := by
  rcases h with ⟨j,h⟩|⟨j,h⟩
  · exact mem_union_left _ (List.mem_toFinset.mpr (by rw [h];simp))
  exact mem_union_right _ (List.mem_toFinset.mpr (by rw [h];simp))

theorem pads_in {i : Fin l} (h : i ∈ W.s.pads) : i ∈ W.J :=
  (mem_union.mp h).elim (fun t => W.s.il t) (fun t => W.s.ir t)

end Panel
namespace ReadingPlan
variable (P : ReadingPlan A m t W) (F) {n d : ℕ}
    (v : Fin 3 → F.Vertex) (lists : Bool → Fin d → SAV.GK k)

def precision (n : ℕ) : Prop :=
  #W.J + max P.red.left.depth P.red.right.depth ≤ n+1

def Mono (n : ℕ) : Prop := ∀ (b : Boxes W) S, S ⊆ W.J →
  recordPair P.marks F n lists (face F (v 0) (alternative F W v b) S) =
    recordPair P.marks F n lists (v 0)

def Norm (a : F.Vertex) (i : Fin l) : Prop :=
  normAt F P.z P.ht P.red.sign (P.red.shift P.red.sign) P.marks a i P.red.left.depth ∧
  normAt F P.z P.ht (!P.red.sign) (P.red.shift (!P.red.sign)) P.marks a i P.red.right.depth

def EdgeNorm : Prop := ∀ i, endsAt W.s.l i ∨ endsAt W.s.r i →
  ∀ b : Bool, P.Norm F (face F (v 0) (pickAt F v b) {i}) i

theorem pair_zero (hs : badPlaces A p ⊆ s.S) (mono : P.Mono F v lists n)
    (depth : P.precision n) (b : Boxes W) (i : Fin l) (y : F.OptionAt i)
    {H : Finset (Fin l)} (hh : H ⊆ W.J)
    (old : F.prime (v 0 i) = F.prime y → P.Norm F (v 0) i)
    (new : i ∈ H → F.prime (alternative F W v b i) = F.prime y →
      P.Norm F (face F (v 0) (alternative F W v b) {i}) i) :
    P.pair F (v 0) (alternative F W v b) (Arch.group k (P.marks.τ (F.prime y))) H = 0 := by
  apply Prod.ext
  · exact at_mark_zero F P.z P.ht _ _ P.marks P.red.left _ _ hs y (mono b) hh
      ((Nat.add_le_add (card_le_card hh) (le_max_left _ _)).trans depth)
      (fun h => (old h).1) (fun h e => (new h e).1)
  exact at_mark_zero F P.z P.ht _ _ P.marks P.red.right _ _ hs y (mono b) hh
    ((Nat.add_le_add (card_le_card hh) (le_max_right _ _)).trans depth)
    (fun h => (old h).2) (fun h e => (new h e).2)

theorem endpoints (hs : badPlaces A p ⊆ s.S) (apart : Apart F W v)
    (mono : P.Mono F v lists n) (depth : P.precision n) (norm : P.EdgeNorm F v) :
    P.EndZero F v := by
  intro b u i hi H hh
  have hp := ends_pad W hi
  rw [mark,marksAt,dite_eq_left hp]
  apply P.pair_zero F v lists hs mono depth b i (pickAt F v (u ⟨i,hp⟩) i) hh
  · exact fun he => (apart_old F W v apart hp _ he).elim
  intro _ _
  have e : face F (v 0) (alternative F W v b) {i} =
      face F (v 0) (pickAt F v (b.1 ⟨i,hp⟩)) {i} := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [face,alternative,hp,pickAt]
    simp [face,hj]
  rw [e]
  exact norm i hi _

end ReadingPlan
end QAProbe
#print axioms QAProbe.Panel.apart_old
#print axioms QAProbe.Panel.apart_new
#print axioms QAProbe.Panel.ends_pad
#print axioms QAProbe.Panel.pads_in
#print axioms QAProbe.ReadingPlan.pair_zero
#print axioms QAProbe.ReadingPlan.endpoints
