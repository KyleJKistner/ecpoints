import MRField.Release.QAProbeSlotGrid

/-! Keep every position of a recorded triple other than the moving
vertex as an explicit name. Repeated occurrences of a name are allowed.
This supplies a clopen equivariant copy test for the host diagram. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace QAProbe.Slot
open MRField.Arrays MRField.Phase QAProbe.Record
open MRChecks.Layout MRChecks.Relabel MRChecks.Tags MRChecks.ReadStep
open MRChecks.Predicate MRChecks.Patterns MRChecks.FiniteGrid
open Finset Filter MeasureTheory
open scoped Classical MeasureTheory Topology
variable {p l : ℕ} [Fact p.Prime] {Γ Λ : Type} {W : Plan p l Λ}
    (code : Question W ↪ ℕ) (L : QAProbe.Record.Tags l) (y : Vertex (Fin l))

abbrev Names := {d : Fin 3 × Fin l // L d.1 d.2 ≠ y d.2}

def initial (d : Names L y) : Tag (Fin l) := (d.val.2,L d.val.1 d.val.2)

theorem off (i : Fin l) (d : Names L y) : (i,y i) ≠ initial L y d := by
  rintro h
  have e : i = d.val.2 := congrArg Prod.fst h
  subst i
  exact d.prop (congrArg Prod.snd h.symm)

variable (n : Names L y → Tag (Fin l))

def directedNames : Prop := ∀ b, (n b).1 = b.val.2

def replace (v : Vertex (Fin l)) : QAProbe.Record.Tags l := fun b i =>
  if e : L b i ≠ y i then (n ⟨(b,i),e⟩).2 else v i

theorem replace_initial : replace L y (initial L y) y = L := by
  funext b i
  rw [replace]
  split
  · rfl
  next h => exact (not_ne_iff.mp h).symm

theorem directed_iff (σ : Perm (Fin l)) (hs : Directions σ) :
    directedNames L y (σ ∘ n) ↔ directedNames L y n :=
  forall_congr' fun b => (congrArg (· = b.val.2) (hs (n b))).to_iff

theorem replace_move (v : Vertex (Fin l)) (σ : Perm (Fin l))
    (hn : directedNames L y n) (b : Fin 3) :
    move σ (replace L y n v b) = replace L y (σ ∘ n) (move σ v) b := by
  funext i
  rw [move,replace,replace]
  by_cases e : L b i ≠ y i
  · rw [dite_eq_left e,dite_eq_left e,Function.comp_apply]
    have eq : (i,(n ⟨(b,i),e⟩).2) = n ⟨(b,i),e⟩ :=
      Prod.ext (hn ⟨(b,i),e⟩).symm rfl
    rw [eq]
  rw [dite_eq_right e,dite_eq_right e]
  rfl

theorem lines_move (v : Vertex (Fin l)) (σ : Perm (Fin l)) (hs : Directions σ)
    (hn : directedNames L y n) :
    (lines (replace L y n v)).map σ =
      lines (replace L y (σ ∘ n) (move σ v)) := by
  rw [lines,lines,List.map_map]
  apply List.map_congr_left
  rintro ⟨b,i⟩ _
  exact Prod.ext (hs _) (congrFun (replace_move L y n v σ hn b) i)

theorem report_move (v : Vertex (Fin l)) (σ : Perm (Fin l)) (hs : Directions σ)
    (hn : directedNames L y n) (ω : Records l Γ Λ) :
    report code (replace L y n v) (readAfter σ ω) =
      report code (replace L y (σ ∘ n) (move σ v)) ω := by
  unfold QAProbe.Record.report
  apply congrArg decode
  funext m
  change (ω (query (code (.inr m)) ((lines (replace L y n v)).map σ))).bit = _
  rw [lines_move L y n v σ hs hn]

variable (Z : Observation W)

def test (v : Vertex (Fin l)) : Set (Records l Γ Λ) :=
  {ω | directedNames L y n ∧ report code (replace L y n v) ω = some Z}

theorem test_initial (ω : Records l Γ Λ) :
    ω ∈ test code L y (initial L y) Z y ↔ report code L ω = some Z := by
  have h : directedNames L y (initial L y) := fun _ => rfl
  simp only [test,Set.mem_ofPred_eq,h,true_and,replace_initial]

theorem test_move (v : Vertex (Fin l)) (σ : Perm (Fin l)) (hs : Directions σ) :
    readAfter σ ⁻¹' test (Γ := Γ) code L y n Z v =
      test code L y (σ ∘ n) Z (move σ v) := by
  ext ω
  change (directedNames L y n ∧ _) ↔ (directedNames L y (σ ∘ n) ∧ _)
  rw [directed_iff L y n σ hs]
  exact and_congr_right fun hn => by rw [report_move code L y n v σ hs hn]

variable [Module.Finite (ZMod p) W.V] [Module.Finite (ZMod p) W.W]
theorem test_clopen (v : Vertex (Fin l)) : IsClopen (test (Γ := Γ) code L y n Z v) := by
  by_cases h : directedNames L y n
  · simpa only [test,h,true_and] using report_clopen (Γ := Γ) code (replace L y n v) (some Z)
  simp [test,h]
  exact isClopen_empty

end QAProbe.Slot
#print axioms QAProbe.Slot.off
#print axioms QAProbe.Slot.replace_initial
#print axioms QAProbe.Slot.directed_iff
#print axioms QAProbe.Slot.replace_move
#print axioms QAProbe.Slot.lines_move
#print axioms QAProbe.Slot.report_move
#print axioms QAProbe.Slot.test_initial
#print axioms QAProbe.Slot.test_move
#print axioms QAProbe.Slot.test_clopen
