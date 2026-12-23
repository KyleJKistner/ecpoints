import MRField.Release.QAInterpPanelActive
import MRField.Release.QAInterpPanelOutside
import MRField.Release.QACornerSeparate

/-! Actual sites for the proper table and the old reference.
The reference can omit one additional lower option. -/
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
section
variable (F j Y u v J')

def kept : Set (Site k) := {w | w ∈ QAInterp.fixed F ∨
    (∃ i, i ≠ j ∧ F.prime (Y i (u i)) = w) ∨ (∃ i ∈ J', F.prime (Y i (v i)) = w)}

def reference (o : Fin l) : Set (Site k) := {w | w ∈ QAInterp.fixed F ∨
    (∃ i, i ≠ j ∧ i ≠ o ∧ F.prime (Y i (u i)) = w) ∨ (∃ i ∈ J', F.prime (Y i (v i)) = w)}

end
local notation "D" => insert j J'
local notation "R" => kept F j Y u v J'
local notation "sites" => faceSites F Y u v ∅ D
local notation "S" => reference F j Y u v J'
local notation "w₀" => F.prime (Y j (u j))
local notation "w₁" => F.prime (Y j (v j))

theorem reference_sub (o : Fin l) : S o ⊆ R := by
  rintro w (h | ⟨i,ne,_,eq⟩ | h)
  · exact .inl h
  · exact .inr (.inl ⟨i,ne,eq⟩)
  exact .inr (.inr h)

theorem removed {o : Fin l} {w : Site k} (hw : w ∈ R) (off : w ∉ S o) :
    w = F.prime (Y o (u o)) := by
  rcases hw with h | ⟨i,ne,rfl⟩ | h
  · exact (off (.inl h)).elim
  · by_cases e : i = o
    · subst i; rfl
    exact (off (.inr (.inl ⟨i,ne,e,rfl⟩))).elim
  exact (off (.inr (.inr h))).elim

theorem lower_mem (i : Fin l) : F.prime (Y i (u i)) ∈ sites :=
  .inr ⟨∅,empty_subset _,i,by simp [Experiment.Axes.Panel.corner,vertex]⟩

theorem upper_mem (i : Fin l) (hi : i ∈ D) : F.prime (Y i (v i)) ∈ sites :=
  .inr ⟨{i},singleton_subset_iff.mpr hi,i,by simp [Experiment.Axes.Panel.corner,vertex]⟩

theorem kept_sub : R ⊆ sites := by
  rintro w (h | ⟨i,_,rfl⟩ | ⟨i,hi,rfl⟩)
  · exact .inl h
  · exact lower_mem i
  exact upper_mem i (mem_insert_of_mem hi)

theorem off_sites {w : Site k} (hw : w ∉ R) (h₀ : w ≠ w₀) (h₁ : w ≠ w₁) : w ∉ sites := by
  rintro (h | ⟨H,sub,i,eq⟩)
  · exact hw (.inl h)
  change F.prime (Y i (vertex u v (∅ ∪ H) i)) = w at eq
  rw [empty_union] at eq
  by_cases hi : i ∈ H
  · rw [show vertex u v H i = v i by simp [vertex,hi]] at eq
    rcases mem_insert.mp (sub hi) with rfl|mem
    · exact h₁ eq.symm
    exact hw (.inr (.inr ⟨i,mem,eq⟩))
  rw [show vertex u v H i = u i by simp [vertex,hi]] at eq
  by_cases e : i = j
  · subst i
    exact h₀ eq.symm
  exact hw (.inr (.inl ⟨i,e,eq⟩))

theorem kept_out (out : j ∉ J') (a : Fin M) : F.prime (Y j a) ∉ R := by
  rintro (h | ⟨i,ne,eq⟩ | ⟨i,hi,eq⟩)
  · exact prime_out F _ h
  · exact F.distinct _ _ ne eq
  exact F.distinct _ _ (show i ≠ j from fun h => out (h ▸ hi)) eq

theorem kept_support (odd : 2 < p) : QACorner.Support (K := k) R p := by
  refine ⟨odd,?_,s.u,s.fixed.clear,?_⟩
  · intro w hw hd
    exact s.fixed.regular.tame w (fun h => hw (.inl (.inl h)))
      (hd.trans (dvd_pow_self p (Nat.succ_ne_zero m)))
  intro w hw hh
  exact s.fixed.out (v := w) (fun h => hw (.inl (.inl h))) ((fin_mem_places w).mpr hh)

end QAInterp.Cut
#print axioms QAInterp.Cut.reference_sub
#print axioms QAInterp.Cut.removed
#print axioms QAInterp.Cut.lower_mem
#print axioms QAInterp.Cut.upper_mem
#print axioms QAInterp.Cut.kept_sub
#print axioms QAInterp.Cut.off_sites
#print axioms QAInterp.Cut.kept_out
#print axioms QAInterp.Cut.kept_support
