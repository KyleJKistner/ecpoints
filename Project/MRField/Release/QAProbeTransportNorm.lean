import MRField.Release.QAProbeTransportFit
import MRField.Release.QAProbeNativeNorm

/-! An anchor mark is normalized in the starting lattice. Equality
of those short recorded colors suffices at any relative position
allowed by the common precision budget. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000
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
open MRChecks.Interpolation
namespace Transport
variable {R : Type} [AddCommGroup R] {L : QAProbe.Native.Working A p t R} (B : Transport L)
    (F : r.Panel e.event) (E : ByOption F) (side : Bool) {q : ℕ}

local notation "π" => Coeff.pi p t

def color (n : ℕ) (u : F.Vertex) (i : Fin l) : Dig π n ↥B.start.space :=
  Submodule.Quotient.mk (B.start.value m side (F.χ u)
    ((E i (u i)).τ (F.prime (u i))))

def Normal (n q : ℕ) (u : F.Vertex) (i : Fin l) : Prop :=
  B.shift = multiplier p t side • QAInterp.representative
    (truncate (shiftDepth q) (B.color F E side n u i))

theorem normal_of_eq {n : ℕ} {u v : F.Vertex} {a b : Fin l}
    (norm : B.Normal F E side n q u a)
    (same : truncate (shiftDepth q) (B.color F E side n u a) =
      truncate (shiftDepth q) (B.color F E side n v b)) :
    B.Normal F E side n q v b := by
  unfold Normal at norm ⊢
  rwa [← same]

namespace Realization
variable {B F E side} {M n : ℕ} {Y : F.Matrix M} {u v : Fin l → Fin M}
    {j : Fin l} {J' : Finset (Fin l)} {ht : t ≤ m}
    (Z : B.Realization F j ht side E Y u v J' n)
local notation "u₀" => F.corner Y u
local notation "v₀" => F.corner Y v
local notation "C₀" => B.column F j ht side

theorem marked (apart : ∀ i, Function.Injective (F.prime ∘ Y i)) (a : Fin l) (b : Fin M) :
    Z.T.cut.Marked a b (optionMark F E Y a b) (B.color F E side n u₀ a) := by
  have h := Z.T.marked a b
  rw [atMarks,atMarks,patch_tau _ _ _ _ apart,patch_tau _ _ _ _ apart] at h
  exact h

theorem high (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (depth : recordingDepth l q ≤ n) (bound : B.depth ≤ q) (scale : L.h ≤ 2*q)
    (a : Fin l) (b : Fin M)
    (I : Finset (Fin l)) (hi : I ⊂ insert j J') (ne : I.Nonempty) (other : I ≠ {a}) :
    Z.Z.raw (optionMark F E Y a b) I ∈ multiples π (l+3) L.U :=
  Relative.high L.P.regular L.inj (B.inside_at bound) (Z.coefficient _)
    (Z.marked apart a b) depth scale I hi ne other

include Z in
theorem normalized (apart : ∀ i, Function.Injective (F.prime ∘ Y i))
    (depth : recordingDepth l q ≤ n) (bound : B.depth ≤ q) (scale : L.h ≤ 2*q)
    (a : Fin l) (norm : B.Normal F E side n q u₀ a) (b : Fin M)
    (I : Finset (Fin l)) (hi : I ⊆ J') :
    (C₀).coeff u₀ v₀ (Arch.group k (optionMark F E Y a b)) I = 0 := by
  have hp := Shape.proper Z.T.cut.out hi
  have hz := Relative.normalized L.P.regular L.inj (B.inside_at bound) (Z.coefficient _)
    (Z.marked apart a b) depth scale norm I (Finset.ssubset_iff_subset_ne.mp hp).1
  obtain ⟨y,hy⟩ := hz
  rw [pow_one] at hy
  rw [Column.coeff,MulEquiv.symm_apply_apply]
  exact ((C₀).decode_eq #I (y := Z.Z.raw _ I) (Z.raw_eq I hp _)).trans
    ((congrArg (C₀).red hy).trans ((C₀).kill y))

end Realization
end Transport
end QAProbe.Native
#print axioms QAProbe.Native.Transport.normal_of_eq
#print axioms QAProbe.Native.Transport.Realization.marked
#print axioms QAProbe.Native.Transport.Realization.high
#print axioms QAProbe.Native.Transport.Realization.normalized
