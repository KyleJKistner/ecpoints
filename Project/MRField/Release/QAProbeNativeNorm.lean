import MRField.Release.QAProbeShapeSource
import MRField.Release.QAInterpScaledMarks

/-! The normalized §5 shift gives zero first coefficient at every
option of the same direction, also after a change of lattice. -/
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

open MRChecks.Power MRChecks.Raw
open MRField.Orbit MRScout.Tower
attribute [local instance 5000] pieceAdd pieceModule


open MRScout MRScout.Tower MRScout.Reduction MRScout.Scalar QACorner
open Inflation
open MRChecks.Interpolation
namespace Working
variable {R : Type} [AddCommGroup R] (L : Working A p t R) (F : r.Panel e.event)
    (E : ByOption F) (side : Bool) {q : ℕ}

local notation "π" => Coeff.pi p t

def Normal (n q : ℕ) (u : F.Vertex) (i : Fin l) : Prop :=
  L.shift = multiplier p t side • QAInterp.representative (truncate (shiftDepth q)
    (Submodule.Quotient.mk (L.P.value m side (F.χ u)
      ((E i (u i)).τ (F.prime (u i)))) : Dig π n L.P.lattice))

omit [NumberField k] in
theorem deeper (hq : L.depth ≤ q) (y : L.P.lattice) :
    π^q • y ∈ LinearMap.range L.inc := by
  have h := L.inside (π^(q-L.depth) • y)
  rw [← mul_smul,← pow_add π,Nat.add_sub_of_le hq] at h
  exact h

namespace Realization
variable {F L E side} {M n : ℕ} {Y : F.Matrix M} {u v : Fin l → Fin M}
    {j : Fin l} {J' : Finset (Fin l)} {ht : t ≤ m}
    (B : L.Realization F j ht side E Y u v J' n)
local notation "u₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "G" => matrixGrid F j ht Y
local notation "C₀" => L.column F j ht side
local notation "D₀" => patch (tameMarks k) F E Y

theorem marked (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) (a : Fin l) (b : Fin M) :
    B.T.cut.Marked a b (optionMark F E Y a b)
      (Submodule.Quotient.mk (L.P.value m side (F.χ u₀) (optionMark F E Y a (u a))) :
        Dig π n L.P.lattice) := by
  have h := B.T.marked a b
  rw [atMarks,atMarks,patch_tau _ _ _ _ apart,patch_tau _ _ _ _ apart] at h
  exact h

include B in
theorem normalized (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (depth : recordingDepth l q ≤ n) (bound : L.depth ≤ q) (scale : L.h ≤ 2*q)
    (a : Fin l) (norm : L.Normal F E side n q u₀ a) (b : Fin M)
    (I : Finset (Fin l)) (hi : I ⊆ J') :
    (C₀).coeff u₀ v₀ (Arch.group k (optionMark F E Y a b)) I = 0 := by
  have hp := Shape.proper B.T.cut.out hi
  have hz := B.realization.mark_normalized (B.marked apart a b) L.inj
    (L.deeper bound) depth scale norm I (Finset.ssubset_iff_subset_ne.mp hp).1
  obtain ⟨y,hy⟩ := hz
  rw [pow_one] at hy
  rw [Column.coeff,MulEquiv.symm_apply_apply]
  exact ((C₀).decode_eq #I (y := B.Z.raw _ I) (B.raw_eq I hp _)).trans
    ((congrArg (C₀).red hy).trans ((C₀).kill y))

end Realization
end Working

namespace Shape
variable (S : Shape A m t W) (F : r.Panel e.event) (E : ByOption F)
    {M n q : ℕ} {Y : F.Matrix M} {u v : Fin l → Fin M}

def Normal (n q : ℕ) (u : F.Vertex) (a : Fin l) : Prop :=
  S.left.Normal F E S.sign n q u a ∧ S.right.Normal F E (!S.sign) n q u a

structure Bounds (q : ℕ) : Prop where
  lb : S.left.depth ≤ q
  lh : S.left.h ≤ 2*q
  rb : S.right.depth ≤ q
  rh : S.right.h ≤ 2*q

variable {S F E}
theorem Pair.normalized (B : S.Pair F E Y u v W.J n)
    (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) (depth : recordingDepth l q ≤ n)
    (bound : S.Bounds q) (a : Fin l) (norm : S.Normal F E n q (F.corner Y u) a)
    (b : Fin M) (I : Finset (Fin l)) (hi : I ⊆ W.J) :
    (S.design F E).val (F.corner Y u) (F.corner Y v) (Arch.group k (optionMark F E Y a b)) I = 0 :=
  Prod.ext (B.x.normalized apart depth bound.lb bound.lh a norm.1 b I hi)
    (B.y.normalized apart depth bound.rb bound.rh a norm.2 b I hi)

end Shape
end QAProbe.Native
#print axioms QAProbe.Native.Working.deeper
#print axioms QAProbe.Native.Working.Realization.marked
#print axioms QAProbe.Native.Working.Realization.normalized
#print axioms QAProbe.Native.Shape.Pair.normalized
