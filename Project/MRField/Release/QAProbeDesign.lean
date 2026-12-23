import MRField.Release.QAProbeNativeTable
import MRField.Release.QAProbeColumns
import MRField.Release.QAInterpPatch

/-! Old unmarked data for normalized tables. Both the primitive and
the simultaneous observation use only the entries whose labels appear
in the query. Marks are selected per option, before sampling. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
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

structure Design (F : r.Panel e.event) (W : Plan p l Λ) where
  z : Fin l
  o : Fin l
  z_out : z ∉ W.J
  o_out : o ∉ W.J
  diff : z ≠ o
  marks : ByOption F
  val : F.Vertex → F.Vertex → Table W k
  agree : ∀ u v w g I, (∀ i ∈ I, v i = w i) → val u v g I = val u w g I

namespace Design
variable (D : Design F W) (u v : F.Vertex)

def sites : Set (Site k) := {w | w ∈ fixed F ∨
  (∃ j, j ≠ D.z ∧ j ≠ D.o ∧ F.prime (u j) = w) ∨ (∃ j ∈ W.J, F.prime (v j) = w)}

theorem le_support {w : Site k} (hw : w ∈ D.sites u v) :
    faceSupport F u v W.J w := by
  rcases hw with h | ⟨j,_,_,h⟩ | h
  · exact .inl h
  · exact .inr (.inl ⟨j,h⟩)
  exact .inr (.inr h)

theorem test_out {j : Fin l} (hi : j = D.z ∨ j = D.o) (x : F.OptionAt j) :
    F.prime x ∉ D.sites u v := by
  rintro (h|⟨i,iz,io,e⟩|⟨i,hm,e⟩)
  · exact prime_out F x h
  · have d := direction F (u i) x (congrArg FinPlace.resPrime e)
    exact hi.elim (fun h => iz (d.trans h)) (fun h => io (d.trans h))
  have d := direction F (v i) x (congrArg FinPlace.resPrime e)
  exact hi.elim (fun h => D.z_out (d.trans h ▸ hm)) (fun h => D.o_out (d.trans h ▸ hm))

def reading : G₀ → ZMod p := primitive W (D.sites u v) (D.val u v)

theorem sites_agree (w : F.Vertex) (same : ∀ i ∈ W.J, v i = w i) :
    D.sites u v = D.sites u w := by
  ext x
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor <;> rintro ⟨j,hj,e⟩
  · exact ⟨j,hj,(same j hj) ▸ e⟩
  exact ⟨j,hj,(same j hj).symm ▸ e⟩

theorem reading_agree (w : F.Vertex) (same : ∀ i ∈ W.J, v i = w i) :
    D.reading u v = D.reading u w := by
  rw [reading,reading,D.sites_agree u v w same]
  exact primitive_eq W (fun g I h => D.agree u v w g I (fun j hj => same j (h hj)))

variable (cols : Fin 3 → F.Vertex)

def joint (g : G₀) : MRChecks.Layout.Vector W := fun slot =>
  if active W slot then D.val (cols 0) (slotAlt F cols slot) g (slot.image Prod.fst)
  else 0

def span : Observation W := Submodule.span (ZMod p) (Set.range (D.joint cols))

theorem joint_cut (g : G₀) (d : Boxes W) (I : Finset (Fin l)) (hi : I ⊆ W.s.cells) :
    D.val (cols 0) (alternative F W cols d) g I = D.joint cols g (cut d.2 I) := by
  have ha : active W (cut d.2 I) := ⟨d.2,I,hi,rfl⟩
  rw [joint,ite_eq_left ha,cut_indices W d.2 hi]
  exact D.agree _ _ _ _ _ (cut_agree F W cols d hi)

def mark (a : Rows W) (j : Fin l) : G₀ :=
  if hj : j ∈ W.s.pads then
    let w := if a ⟨j,hj⟩ then cols 2 j else cols 1 j
    Arch.group k ((D.marks j w).τ (F.prime w))
  else 1

theorem inertia (a : Rows W) (j : Fin l) : optionInertia F (D.mark cols a j) := by
  rw [mark]
  split
  · exact Panel.marked F _ _
  exact .inl rfl

abbrev BoxAt := Box W (D.sites u v) (D.val u v) t D.z

structure Row (d : Boxes W) where
  box : D.BoxAt (cols 0) (alternative F W cols d)
  left : ∀ a, box.twin.X.Switches (D.mark cols a) (W.s.matchAt a d.1)
  right : ∀ a, box.twin.Y.Switches (D.mark cols a) (-W.s.matchAt a d.1)
  ends : ∀ a j, endsAt W.s.l j ∨ endsAt W.s.r j →
    ∀ I ⊆ W.J, D.val (cols 0) (alternative F W cols d) (D.mark cols a j) I = 0

def eligible : Prop := ∀ d, Nonempty (D.Row cols d)

end Design
end QAProbe.Native
#print axioms QAProbe.Native.Design.le_support
#print axioms QAProbe.Native.Design.test_out
#print axioms QAProbe.Native.Design.sites_agree
#print axioms QAProbe.Native.Design.reading_agree
#print axioms QAProbe.Native.Design.joint_cut
#print axioms QAProbe.Native.Design.inertia
