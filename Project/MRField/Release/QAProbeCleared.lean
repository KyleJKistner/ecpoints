import MRField.Release.QAProbeLattice
import MRField.Release.QAProbeDifference

/-! Testing lattice membership on a closed face. The test is unchanged
when unused options are altered. A constant direction may be adjoined
without requiring any new divisibility at positive order. -/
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
open Panel MRField.Orbit
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} {F : r.Panel e.event} {Λ : Type} {W : Plan p l Λ}

local notation "G₀" => GK (Arch.number k)


open MRChecks.Raw MRChecks.Interpolation MRChecks.Power
variable {j : Fin l} {ht : t ≤ m} {sign : Bool} {shift : Trace A p t}
  {u v w : F.Vertex} {B H : Finset (Fin l)} {o : Fin l}

namespace Panel

theorem face_congr (sub : H ⊆ B) (he : ∀ i ∈ B, v i = w i) :
    face F u v H = face F u w H := by
  funext i
  by_cases hi : i ∈ H
  · simp only [face,ite_eq_left hi,he i (sub hi)]
  simp only [face,ite_eq_right hi]

theorem repeated (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m) (sign : Bool) (shift : Trace A p t)
    (u v : F.Vertex) (same : v o = u o) (g : G₀) (ho : o ∈ H) :
    diff (vertices F j ht sign shift u v g) ∅ H = 0 := by
  let X := vertices F j ht sign shift u v g
  have e : diff X {o} (H.erase o) = diff X ∅ (H.erase o) := by
    unfold diff
    apply sum_congr rfl
    intro S _
    have eq : face F u v ({o} ∪ S) = face F u v (∅ ∪ S) := by
      funext i
      by_cases hi : i = o
      · subst i; simp [face,same]
      simp [face,hi]
    simp only [X,vertices,eq]
  exact (congrArg (diff X ∅) (insert_erase ho).symm).trans
    ((step X ∅ (H.erase o) o (notMem_erase o H)).trans (sub_eq_zero.mpr e))

theorem old_repeated (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m) (sign : Bool) (shift : Trace A p t)
    (u v : F.Vertex) (same : v o = u o) (g : G₀) (ho : o ∈ H) :
    oldCoeff F j ht sign shift u v g H = 0 := by
  change unscale #H (diff (vertices F j ht sign shift u v g) ∅ H) = _
  rw [repeated F j ht sign shift u v same g ho]
  simpa only [smul_zero] using unscale_mul (p := p) (t := t) #H (0 : Trace A p t)

end Panel
namespace LatticeMap
variable {V : Type} [AddCommGroup V] (L : LatticeMap A p t V)

structure Cleared (F : r.Panel e.event) (j : Fin l) (ht : t ≤ m)
    (sign : Bool) (shift : Trace A p t) (u v : F.Vertex) (B : Finset (Fin l)) : Prop where
  trace : Panel.Integral F j ht sign shift u v B
  mem : ∀ g, ∀ H ⊆ B, L.f (oldCoeff F j ht sign shift u v g H) ∈
    multiples (Coeff.pi p t) L.d L.T

variable {L}
namespace Cleared
variable (ok : L.Cleared F j ht sign shift u v B)

include ok in
theorem restrict (sub : H ⊆ B) : L.Cleared F j ht sign shift u v H :=
  ⟨fun g _ h => ok.trace g _ (h.trans sub),fun g _ h => ok.mem g _ (h.trans sub)⟩

include ok in
theorem change (he : ∀ i ∈ B, w i = v i) : L.Cleared F j ht sign shift u w B where
  trace := by
    apply from_eval _ _ _ _ _ _ _ (oldCoeff F j ht sign shift u v)
    intro g S hs
    rw [ok.trace.eval g hs,vertices,vertices,face_congr (u := u) hs he]
  mem := by
    intro g I hi
    rw [old_agree F j ht sign shift u w v g I (fun a ha => he a (hi ha))]
    exact ok.mem _ _ hi

include ok in
theorem constant (same : v o = u o) : L.Cleared F j ht sign shift u v (insert o B) where
  trace := by
    intro g I hi
    by_cases ho : o ∈ I
    · rw [repeated F j ht sign shift u v same g ho]
      exact Submodule.zero_mem _
    exact ok.trace _ _ (fun i hi' => (mem_insert.mp (hi hi')).resolve_left (by
      intro h; exact ho (h ▸ hi')))
  mem := by
    intro g I hi
    by_cases ho : o ∈ I
    · rw [old_repeated F j ht sign shift u v same g ho,map_zero]
      exact Submodule.zero_mem _
    exact ok.mem _ _ (fun i hi' => (mem_insert.mp (hi hi')).resolve_left (by
      intro h; exact ho (h ▸ hi')))

end Cleared
end LatticeMap
end QAProbe

#print axioms QAProbe.Panel.old_repeated
#print axioms QAProbe.LatticeMap.Cleared.restrict
#print axioms QAProbe.LatticeMap.Cleared.change
#print axioms QAProbe.LatticeMap.Cleared.constant
