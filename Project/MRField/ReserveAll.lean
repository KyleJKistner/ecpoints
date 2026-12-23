import MRField.LayerTrial
import MRField.FixedHeight
import MRField.Release.QAInterpJointReserve

/-! # Simultaneous preparation before the rank-growth layer is known -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 11100
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open QAInterp ChangeLattice
open scoped Classical
attribute [local instance 5000] pieceAdd pieceModule
variable {k : Type} [Field k] [NumberField k] {V : SAV.AbVar k}
    {p m t B : ℕ} [hp : Fact p.Prime]

namespace ChangeLattice.ConstituentsAt
variable [Algebra k ℂ] (C : ConstituentsAt V p t)

structure Precision (B : ℕ) where
  r : ℕ
  q : ℕ
  initial : r+1 ≤ q
  high : ∀ w, C.dualCost r w + (r+1) + (B+1) ≤ q
  orbit : ∀ i b, Initial.enough (Coeff.pi p t) r (B+2)
    (fun g => (C.pieces i b).representation g)

theorem precision_exists (B : ℕ) : Nonempty (C.Precision B) := by
  obtain ⟨r,q,hq,high,orb⟩ := C.precision B
  exact ⟨⟨r,q,hq,high,orb⟩⟩

variable {C} (Z : C.Precision B)

theorem Precision.left_room (w : C.I) : (C.proj w).l + (Z.r+1) ≤ Z.q := by
  have h := Z.high w
  unfold dualCost at h
  omega

theorem Precision.right_room (w : C.I) : (C.proj w).l + C.dualCost Z.r w ≤ 2*Z.q := by
  have h₀ := Z.left_room w
  have := Z.high w
  omega

end ChangeLattice.ConstituentsAt

namespace Sampling
open Auxiliary
variable {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
    (V : SAV.AbVar k) (s : Setup h (p^(m+1)))

structure ReservedLayer (q : ℕ) : Prop where
  clean : ∀ v ∉ s.S, Ambient.Good V p v.resPrime
  exceptions : QAInterp.exceptions V p ⊆ s.S
  sound : ∀ v ∉ s.S, QACorner.Good.sound V p v.resPrime
  frobenius : ∀ v ∉ s.S, QACorner.Good.Frobenius V p v.resPrime
  split : ∃ d, 2*q+2 ≤ d ∧ TrivialAt V (p^d) L

variable [Algebra k ℂ]

theorem forced_layer (C : ∀ i, ConstituentsAt V p i) (odd : 2 < p)
    (extra : Finset (Site k)) (hf : ¬ QuestionA V p (m+1)) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (h' : Arch.number k ≤ K)
        (y : Setup h' (p^(m+1))), extra ⊆ y.S ∧
      ∃ t < m+1, ∃ (B : ℕ) (Z : (C t).Precision B),
        ReservedLayer V y Z.q ∧ fixed_budget y V t B := by
  obtain ⟨L,hL,h,s,height,clean,force⟩ := prepare_first (m := m) V odd
  let chooseZ (i : Fin (m+1)) : (C i).Precision (height i) :=
    Classical.choice ((C i).precision_exists (height i))
  obtain ⟨d,hd⟩ := (Set.finite_range (fun i => 2*(chooseZ i).q+2)).bddAbove
  have := s.gal
  obtain ⟨K,hK,h',y,le,sub,exc,split,sound,frob⟩ :=
    QAInterp.joint_setup V h p m d (s.S ∪ extra)
  have old : s.S ⊆ y.S := Finset.subset_union_left.trans sub
  obtain ⟨i,budget⟩ := force K h' y le old hf
  exact ⟨K,hK,h',y,Finset.subset_union_right.trans sub,i,i.isLt,height i,chooseZ i,
    ⟨fun v hv => clean v fun h₀ => hv (old h₀),exc,sound,frob,d,
      hd (Set.mem_range_self i),split⟩,budget⟩

end Sampling
end MRField
#print axioms MRField.ChangeLattice.ConstituentsAt.Precision.right_room
#print axioms MRField.Sampling.forced_layer
