import MRField.Release.QACornerRetain
import MRField.Release.QACornerReserve

/-! # The support used to choose the old primitive

Only the fixed support, the unvaried options outside the extended box
and the pairs of old directions occur.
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
variable (o : Fin l)

def oldSupport : Set (Site k) :=
  {w | w ∈ fixed F ∨ ∃ j, j ≠ z ∧ j ≠ o ∧
    (F.prime (Y j (u j)) = w ∨ j ∈ I ∧ F.prime (Y j (v j)) = w)}

local notation "S" => oldSupport F Y u v z I o
local notation "b₀" => vertex u v (Singleton.singleton o)
local notation "R" => retain F Y b₀ v z I

theorem independent (u' v' : Fin l → Fin M)
    (anchors : ∀ j, j ≠ z → j ≠ o → u j = u' j)
    (upper : ∀ j ∈ I, v j = v' j) : S = oldSupport F Y u' v' z I o := by
  ext w
  simp only [oldSupport,Set.mem_ofPred_eq]
  apply or_congr Iff.rfl
  refine exists_congr fun j => ?_
  apply and_congr_right
  intro hz
  apply and_congr_right
  intro ho
  rw [anchors j hz ho]
  exact or_congr Iff.rfl (and_congr_right fun hj => by rw [upper j hj])

theorem excludes {j : Fin l} (out : j = z ∨ j = o) (y : F.OptionAt j) :
    F.prime y ∉ S := by
  rintro (h | ⟨d,hz,ho,hd⟩)
  · exact prime_out F y h
  have ne : d ≠ j := by rintro rfl; exact out.elim hz ho
  rcases hd with hd|⟨_,hd⟩ <;> exact F.distinct _ _ ne hd

theorem support (odd : 2 < p) : Support S p :=
  support_of_setup s odd (fun _ hv => .inl (.inl hv))

theorem extended (out : o ∉ D) : R = insert (F.prime (Y o (v o))) S := by
  have ne : o ≠ z := fun h => out (mem_insert.mpr (.inl h))
  ext w
  constructor
  · rintro (hw | ⟨j,hz,hj⟩)
    · exact .inr (.inl hw)
    by_cases ho : j = o
    · subst j
      have eq : F.prime (Y o (v o)) = w := by
        simpa [row,Experiment.Axes.Panel.corner,vertex] using hj
      exact .inl eq.symm
    refine .inr (.inr ⟨j,hz,ho,?_⟩)
    by_cases mem : j ∈ I <;>
      simpa [row,Experiment.Axes.Panel.corner,vertex,hz,ho,mem] using hj
  rintro (rfl | h | ⟨j,hz,ho,hj⟩)
  · exact .inr ⟨o,ne,.inl (by simp [row,Experiment.Axes.Panel.corner,vertex])⟩
  · exact .inl h
  refine .inr ⟨j,hz,?_⟩
  by_cases mem : j ∈ I <;>
    simpa [row,Experiment.Axes.Panel.corner,vertex,hz,ho,mem] using hj

end QACorner.Rows
#print axioms QACorner.Rows.independent
#print axioms QACorner.Rows.excludes
#print axioms QACorner.Rows.support
#print axioms QACorner.Rows.extended
