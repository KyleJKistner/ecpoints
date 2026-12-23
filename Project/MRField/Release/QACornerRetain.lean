import MRField.Release.QACornerLocalChar
import MRField.Release.QACornerQuiet
import MRField.Release.QACornerArithmetic

/-! # The exact finite set retained in the comparison

The local calculation uses the fixed support and the two endpoints
of every direction other than the distinguished direction. Outside
the varying set those endpoints are the same place.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9000
namespace QACorner.Rows
open MRField MRField.Sampling MRField.Orbit QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells
variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (Y : F.Matrix M) (u v : Fin l → Fin M)
  (z : Fin l) (I : Finset (Fin l)) (ht : t ≤ m)
local notation "D" => insert z I
local notation "B" => matrixGrid F z ht Y
local notation "η" => atVertex B u v false
local notation "G" => SAV.GK k
local notation "K₀" => Arch.number k
local notation "R" => row F Y u v

def retain : Set (Site k) :=
  {w | w ∈ fixed F ∨ ∃ a, a ≠ z ∧ (F.prime (R ∅ a) = w ∨ F.prime (R D a) = w)}

local notation "S" => retain F Y u v z I

theorem finite_retain : (S).Finite := by
  let old := fun j => r.old F.rest j
  have f : (fixed F).Finite := (Finset.finite_toSet s.S).union (Set.finite_range old)
  let W := Set.range (fun j => F.prime (R ∅ j)) ∪ Set.range (fun j => F.prime (R D j))
  have fw : W.Finite := (Set.finite_range _).union (Set.finite_range _)
  refine (f.union fw).subset ?_
  rintro w (h | ⟨j,_,h|h⟩)
  · exact .inl h
  · exact .inr (.inl ⟨j,h⟩)
  exact .inr (.inr ⟨j,h⟩)

theorem avoid (y : F.OptionAt z) : F.prime y ∉ S := by
  rintro (h | ⟨a,ne,ha|ha⟩)
  · exact prime_out F y h
  · exact F.distinct _ _ ne ha
  exact F.distinct _ _ ne ha

theorem inactive (W T : Finset (Fin l)) (a : Fin l) (j : Point)
    (atPlace : Point.place k j = F.prime (R W a))
    (different : F.prime (R W a) ≠ F.prime (R T a)) :
    ∀ g : Point.group k j, g.val ∈ inertia j.1.val → η T (Point.map k j g) = 1 := by
  apply omitted F Y u v z ht j (by rw [atPlace]; exact prime_out F _) T
  intro b
  rw [atPlace]
  by_cases he : b = a
  · subst b
    exact different.symm
  exact F.distinct _ _ he

theorem endpoints (T : Finset (Fin l)) (sub : T ⊆ D) (a : Fin l) :
    R T a = R ∅ a ∨ R T a = R D a := by
  by_cases h : a ∈ T
  · right
    simp [row,Experiment.Axes.Panel.corner,vertex,h,sub h]
  left
  simp [row,Experiment.Axes.Panel.corner,vertex,h]

theorem outside (w : Site k) (hw : w ∉ S)
    (old : w ≠ F.prime (R ∅ z)) (new : w ≠ F.prime (R D z)) :
    UnramifiedAt z I η (standard w) := by
  intro T sub
  apply omitted F Y u v z ht (standard w) (by rw [Point.standard_place]; exact fun h => hw (.inl h)) T
  intro a
  rw [Point.standard_place]
  rcases endpoints F Y u v z I T sub a with he | he
  · rw [he]
    intro hv
    by_cases hz : a = z
    · subst a
      exact old hv.symm
    exact hw (.inr ⟨a,hz,.inl hv⟩)
  rw [he]
  intro hv
  by_cases hz : a = z
  · subst a
    exact new hv.symm
  exact hw (.inr ⟨a,hz,.inr hv⟩)

end QACorner.Rows
#print axioms QACorner.Rows.finite_retain
#print axioms QACorner.Rows.avoid
#print axioms QACorner.Rows.inactive
#print axioms QACorner.Rows.endpoints
#print axioms QACorner.Rows.outside
