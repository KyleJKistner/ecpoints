import MRField.Release.QAInterpPanelRegion

/-! The retained alternatives at the standard prolongation of each
prime. A marked prolongation is chosen freshly only for this proof. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
namespace QAInterp.Cut
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel

variable {k : Type} [Field k] [NumberField k] {p m t l M n d q h₀ b₀ : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event}
  {j : Fin l} {ht : t ≤ m}
  {Y : F.Matrix M} {u v : Fin l → Fin M} {J' : Finset (Fin l)} {side : Bool}
variable (same : ∀ S ⊂ insert j J', F.color (F.corner Y (QAInterp.vertex u v S)) =
    F.color (F.corner Y (QAInterp.vertex u v ∅)))
local notation "D" => insert j J'
local notation "G₀" => matrixGrid F j ht Y
local notation "η" => atVertex G₀ u v side
local notation "W" => fun S => F.corner Y (vertex u v S)
local notation "sites" => faceSites F Y u v ∅ D
variable (many : 2 < #(insert j J'))
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (good : ∀ w ∉ s.S, QACorner.Good.sound A p w.resPrime)
    (field : TrivialAt A (p^n) K)
local notation "R" => kept F j Y u v J'

theorem standard_option (ht : t ≤ m) (i : Fin l) (y : F.OptionAt i) :
    ∃ marks : Marks k, marks.point (F.prime y) = QACorner.standard (F.prime y) ∧
      Normalized F ht y marks := by
  obtain ⟨marks,eq,h⟩ := choose_option F ht y (pointAt _) (finPlace_pointAt _)
  exact ⟨marks,by unfold Marks.point QACorner.standard; rw [eq],h⟩

include same many

theorem not_changed (i : Fin l) (eq : i ∉ D ∨ u i = v i) :
    QACorner.ConstantAt j J' η (QACorner.standard (F.prime (Y i (u i)))) := by
  obtain ⟨marks,e,_⟩ := standard_option ht i (Y i (u i))
  rw [← e]
  apply unchanged_at same many marks i
  intro B hb
  by_cases hi : i ∈ B
  · exact (show vertex u v B i = v i by simp [vertex,hi]).trans
      (eq.resolve_left fun ne => ne (hb hi)).symm
  simp [vertex,hi]

include apart good field

theorem old_moving (i : Fin l) (hi : i ∈ D) (ne : u i ≠ v i) :
    QACorner.Moving A j J' η n (QACorner.standard (F.prime (Y i (u i)))) i := by
  obtain ⟨marks,e,ok⟩ := standard_option ht i (Y i (u i))
  rw [← e]
  exact ⟨lower_at same many marks i,_,.inl (old_active marks apart good field i hi ne ok)⟩

theorem new_moving (i : Fin l) (hi : i ∈ D) (ne : u i ≠ v i) :
    QACorner.Moving A j J' η n (QACorner.standard (F.prime (Y i (v i)))) i := by
  obtain ⟨marks,e,ok⟩ := standard_option ht i (Y i (v i))
  rw [← e]
  exact ⟨upper_at same many marks i hi,_,.inr (new_active marks apart good field i hi ne ok)⟩

theorem retained (w : ↥R) : QACorner.ConstantAt j J' η (QACorner.standard w.val) ∨
    ∃ i ∈ J', QACorner.Moving A j J' η n (QACorner.standard w.val) i := by
  obtain ⟨w,h⟩ := w
  change QACorner.ConstantAt j J' η (QACorner.standard w) ∨
    ∃ i ∈ J', QACorner.Moving A j J' η n (QACorner.standard w) i
  rcases h with h | ⟨i,ne,rfl⟩ | ⟨i,hi,rfl⟩
  · exact .inl (stationary_fixed _ (by rwa [QACorner.Point.standard_place]))
  · by_cases hi : i ∈ J'
    · by_cases he : u i = v i
      · exact .inl (not_changed same many i (.inr he))
      exact .inr ⟨i,hi,old_moving same many apart good field i (mem_insert_of_mem hi) he⟩
    exact .inl (not_changed same many i (.inl (by simp [hi,ne])))
  by_cases he : u i = v i
  · rw [← he]
    exact .inl (not_changed same many i (.inr he))
  exact .inr ⟨i,hi,new_moving same many apart good field i (mem_insert_of_mem hi) he⟩

end QAInterp.Cut
#print axioms QAInterp.Cut.standard_option
#print axioms QAInterp.Cut.not_changed
#print axioms QAInterp.Cut.old_moving
#print axioms QAInterp.Cut.new_moving
#print axioms QAInterp.Cut.retained
