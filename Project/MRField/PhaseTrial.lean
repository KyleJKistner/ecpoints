import MRField.PhaseWeight

/-!
# A masked trial on the actual finite uniform alphabet
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace MRField.Phase
open Finset Function MRChecks MRChecks.Box
open MRField.Sampling.Uniform MRField.Sites
open scoped BigOperators Classical
variable {I : Type} [DecidableEq I] [Fintype I]
  {X : I → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] {M : ℕ}

open Arrays MRChecks.Tags MRChecks.Relabel
variable {x u : Vertex I} {S : Finset (Tag I)}

variable {p : ℕ} [Fact p.Prime]
namespace Mesh
variable (D : Mesh x u M) (J : Finset I) (A : Matrix X M → Prop)
    (label : Matrix X M → ZMod p) (mask : I → Matrix X M → Prop)

structure Data (D : Mesh x u M) (J : Finset I) (A : Matrix X M → Prop)
    (label : Matrix X M → ZMod p) (mask : I → Matrix X M → Prop) : Prop where
  old : ∀ i ∈ J, ∀ w y, A (update w (D.pos i,true) y) ↔ A w
  fresh : ∀ i ∈ J, ∀ w y, label (update w (D.pos i,true) y) = label w
  spares : ∀ i ∈ J, ∀ j ∈ J, ∀ w y, mask i (update w (D.pos j,true) y) ↔ mask i w
  missing : ∀ i ∈ J, ∀ w y, mask i (update w (D.pos i,false) y) ↔ mask i w

omit [Fintype I] [DecidableEq I] in
theorem unique : Injective D.pos := fun _ _ h => congrArg Prod.fst h

variable {D J A label mask}
namespace Data
variable (H : D.Data J A label mask)

def trial (H : D.Data J A label mask) : Masked.Trial p where
  I := I × Fin M
  A := ∀ i, X i
  dirs := J.toList.map D.pos
  uniq := J.nodup_toList.map D.unique
  f := raw A label
  w t w := flag (mask t.1 w)
  replicated := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    rw [mem_toList] at hi
    intro w y
    rw [raw,raw,H.fresh i hi,propext (H.old i hi w y)]
  fresh := by
    intro t ht q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    rw [mem_toList] at hi hj
    intro w y
    exact congrArg flag (propext (H.spares i hi j hj w y))
  missed := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    rw [mem_toList] at hi
    intro w y
    exact congrArg flag (propext (H.missing i hi w y))
  bounded := fun _ _ _ => abs_flag _
  label := label
  residual := D.score J A label
  factor := D.factor J A label

theorem length : H.trial.dirs.length = J.card := by simp [trial]

def passed (A : Matrix X M → Prop) (mask : I → Matrix X M → Prop) (J : Finset I)
    (w : Matrix X M) := A w ∧ ∀ i ∈ J, mask i w

theorem correlation :
    Masked.correlation H.trial =
      prob (fun w => passed A mask J w ∧ label w = 0) - prob (passed A mask J) * (1/(p:ℝ)) := by
  change (𝔼 w, raw A label w * ∏ t ∈ (J.toList.map D.pos).toFinset, flag (mask t.1 w)) = _
  unfold prob
  rw [expect_mul,← expect_sub_distrib]
  refine expect_congr rfl fun w _ => ?_
  have he : (J.toList.map D.pos).toFinset = J.image D.pos := by ext; simp
  rw [he,prod_image D.unique.injOn]
  change raw A label w * (∏ i ∈ J, flag (mask i w)) = _
  rw [flag_prod,raw,centered]
  unfold flag passed
  split_ifs <;> first | ring1 | grind

end Data
end Mesh
end MRField.Phase
#print axioms MRField.Phase.Mesh.Data.correlation
