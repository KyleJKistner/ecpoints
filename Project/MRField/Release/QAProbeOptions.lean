import MRField.Release.QAProbeSwitches
import MRField.Release.QAProbeChoice
import MRField.Release.QAInterpPatch
import MRField.Release.QAInterpDigits

/-! Use the §5 per-option normalizations and finite palette on older
triples. Only agreement of the supplied patch on the selected options
is relevant. -/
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

namespace ReadingPlan
variable (P : ReadingPlan A m t W) (F) (v : Fin 3 → F.Vertex)
    (E : ByOption F) {n d q M : ℕ} (lists : Bool → Fin d → SAV.GK k)

/-- Exactly the τ-compatibility needed on the selected columns. -/
structure Aligned : Prop where
  ok : NormalOptions F P.ht E
  tau : ∀ b i, P.marks.τ (F.prime (v b i)) = (E i (v b i)).τ (F.prime (v b i))

theorem aligned_patch (D : Marks k) (ok : NormalOptions F P.ht E)
    (Y : F.Matrix M) (sep : ∀ i, Function.Injective (F.prime ∘ Y i))
    (inY : ∀ b i, ∃ j, v b i = Y i j) :
    (P.usingMarks (patch D F E Y)).Aligned F v E := by
  refine ⟨ok,?_⟩
  intro b i
  obtain ⟨j,he⟩ := inY b i
  rw [he]
  exact patch_tau D F E Y sep i j

def Listed (z : F.Vertex) := ∀ i, ∃ b, z i = v b i

theorem listed_base : Listed F v (v 0) := fun _ => ⟨0,rfl⟩

theorem listed_face (b : Boxes W) (S : Finset (Fin l)) :
    Listed F v (face F (v 0) (alternative F W v b) S) := by
  intro i
  by_cases hi : i ∈ S
  · rw [face,ite_eq_left hi]
    exact alternative_mem F W v b i
  exact ⟨0,ite_eq_right hi⟩

variable {P F v E}

theorem Aligned.atOption (H : P.Aligned F v E) {z : F.Vertex} (hz : Listed F v z)
    (i : Fin l) : P.marks.τ (F.prime (z i)) = (E i (z i)).τ (F.prime (z i)) := by
  obtain ⟨b,he⟩ := hz i
  rw [he]
  exact H.tau b i

theorem Aligned.rotation (H : P.Aligned F v E) {z : F.Vertex} (hz : Listed F v z)
    (i : Fin l) :
    Character.rotation (layer_order F P.z P.ht z) (P.marks.τ (F.prime (z i))) =
      generator (p^(t+1)) := by
  rw [H.atOption hz]
  exact active_rotation F P.ht z i _ (H.ok i (z i))

theorem Aligned.rotates (H : P.Aligned F v E) (pos : P.red.sign = true) :
    P.Rotates F v := by
  intro i _ b
  let z := face F (v 0) (alternative F W v b) {i}
  have eq : alternative F W v b i = z i := by simp [z,face]
  have hv := H.rotation (listed_face F v b {i}) i
  change turnAt F P.z P.ht P.red.sign z (P.marks.τ (F.prime (alternative F W v b i))) = _
  rw [eq,pos]
  change ((Character.rotation (layer_order F P.z P.ht z) (P.marks.τ (F.prime (z i))))⁻¹)⁻¹ = _
  rw [inv_inv]
  exact hv

theorem Aligned.colour (H : P.Aligned F v E) {z : F.Vertex} (hz : Listed F v z) (n : ℕ) :
    recordPair P.marks F n lists z = optionPair F E n lists z := by
  funext b
  refine Prod.ext ?_ rfl
  funext i
  simp only [recordPair,paint,optionPair,H.atOption hz]

theorem Aligned.mono (H : P.Aligned F v E)
    (common : ∀ b : Boxes W, ∀ S ⊆ W.J, optionPair F E n lists
        (face F (v 0) (alternative F W v b) S) = optionPair F E n lists (v 0)) :
    P.Mono F v lists n := by
  intro b S hs
  rw [H.colour lists (listed_face F v b S),H.colour lists (listed_base F v)]
  exact common b S hs

end ReadingPlan
end QAProbe
#print axioms QAProbe.ReadingPlan.aligned_patch
#print axioms QAProbe.ReadingPlan.listed_face
#print axioms QAProbe.ReadingPlan.Aligned.atOption
#print axioms QAProbe.ReadingPlan.Aligned.rotation
#print axioms QAProbe.ReadingPlan.Aligned.rotates
#print axioms QAProbe.ReadingPlan.Aligned.colour
#print axioms QAProbe.ReadingPlan.Aligned.mono
