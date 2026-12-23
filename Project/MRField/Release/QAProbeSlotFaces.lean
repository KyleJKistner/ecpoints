import MRField.Release.QAProbeDelta
import MRField.Release.QAProbeSlotTags
import MRField.Release.QAProbeDesign

/-! Replace the two alternatives independently at their physical tags.
Every arithmetic coefficient outside the changed tags stays fixed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6200
namespace QAProbe.Slot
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

open MRChecks.Relabel MRChecks.Differences MRChecks.Raw
open MRChecks.Replacement
open QAProbe.Native
variable (q u : MRChecks.Tags.Vertex (Fin l)) (w : F.Vertex)
    (B : ∀ i, Bool → Bool → F.OptionAt i) (j : Slots l)

def copies (z : Tag (Fin l) → Bool) : Fin 3 → F.Vertex :=
  ![w,fun i => B i false (z (i,q i)),fun i => B i true (z (i,u i))]

def node (a : Tag (Fin l) → Option Bool) : F.Vertex := fun i =>
  if i ∈ j.image Prod.fst then
    match a (selected q u j i) with
    | none => w i
    | some b => B i (bit j i) b
  else w i

local notation "N" => node q u w B j
local notation "Y" => copies q u w B
local notation "H" => j.image Prod.fst

theorem base : N (fun _ => none) = w := by
  funext i
  rw [node]
  split <;> rfl

theorem alternative (z : Tag (Fin l) → Bool) (i : Fin l) (hi : i ∈ H) :
    N (lift z) i = slotAlt F (Y z) j i := by
  have sel : selected q u j i = (i,if bit j i then u i else q i) := rfl
  rw [node,ite_eq_left hi,lift,Function.comp_apply,sel,slotAlt]
  by_cases h : (i,true) ∈ j
  · have hb : bit j i = true := decide_eq_true h
    rw [hb,ite_eq_left h]
    rfl
  have hb : bit j i = false := decide_eq_false h
  rw [hb,ite_eq_right h]
  rfl

theorem agree_at (i : Fin l) (a b : Tag (Fin l) → Option Bool)
    (h : a (selected q u j i) = b (selected q u j i)) :
    N a i = N b i := by
  rw [node,node,h]

variable {j}
theorem corner_node (act : active W j)
    (a x : Tag (Fin l) → Option Bool) (S : Finset (Fin l)) :
    N (Delta.corner Prod.fst a x (tags q u j).toList S) = face F (N a) (N x) S := by
  funext i
  rw [face]
  by_cases hi : i ∈ H
  · have hm := mem_toList.mpr (selected_mem q u act hi)
    have he : (selected q u j i).1 = i := rfl
    by_cases hs : i ∈ S
    · rw [ite_eq_left hs]
      apply agree_at
      rw [Delta.corner,he,ite_eq_right (fun h => h.2 hs)]
    rw [ite_eq_right hs]
    apply agree_at
    rw [Delta.corner,he,ite_eq_left ⟨hm,hs⟩]
  split <;> rw [node,node,ite_eq_right hi,ite_eq_right hi]

theorem node_delta {V : Type} [AddCommGroup V] (act : active W j)
    (a x : Tag (Fin l) → Option Bool) (f : F.Vertex → V) :
    delta a (tags q u j).toList (f ∘ N) x =
      diff (fun S => f (face F (N a) (N x) S)) ∅ H := by
  have h := Delta.bridge Prod.fst a x (tags q u j).toList (f ∘ N)
    (fun S => f (face F (N a) (N x) S)) (nodup q u act)
    (fun S _ => congrArg f (corner_node q u w B act a x S))
  rwa [toList_toFinset,fst_eq] at h

theorem joint (D : Design F W) (act : active W j)
    (z : Tag (Fin l) → Bool) (g : GK (Arch.number k)) :
    D.joint (Y z) g j = D.val w (N (lift z)) g H := by
  rw [Design.joint,ite_eq_left act]
  exact D.agree w _ _ g _ (fun i hi => (alternative q u w B j z i hi).symm)

theorem misses (D : Design F W) (g : GK (Arch.number k))
    (j : Slots l) (t : Tag (Fin l)) (ht : t ∉ tags q u j) :
    Misses t (fun z => D.joint (Y z) g j) := by
  intro z b
  change D.joint (Y (Function.update z t b)) g j = D.joint (Y z) g j
  by_cases act : active W j
  · rw [joint q u w B D act,joint q u w B D act]
    apply D.agree
    intro i hi
    have ne : selected q u j i ≠ t := fun e => ht (e ▸ selected_mem q u act hi)
    apply agree_at
    exact congrArg some (Function.update_of_ne ne b z)
  rw [Design.joint,Design.joint,ite_eq_right act,ite_eq_right act]

end QAProbe.Slot
#print axioms QAProbe.Slot.base
#print axioms QAProbe.Slot.alternative
#print axioms QAProbe.Slot.corner_node
#print axioms QAProbe.Slot.node_delta
#print axioms QAProbe.Slot.joint
#print axioms QAProbe.Slot.misses
