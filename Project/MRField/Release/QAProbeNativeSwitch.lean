import MRField.Release.QAProbeNativeIdle
import MRField.Release.QAProbeEndpoints

/-! Rotation signs of the two normalized coefficients at the
optionwise marks of a separated triple. -/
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
namespace Shape
variable (S : Shape A m t W) (F : r.Panel e.event) (E : ByOption F)
    (v : Fin 3 → F.Vertex)

local notation "D" => S.design F E

theorem mark_eq (a : Rows W) (i : Fin l) (hi : i ∈ W.s.pads) :
    (D).mark v a i = Arch.group k ((E i (pickAt F v (a ⟨i,hi⟩) i)).τ
      (F.prime (pickAt F v (a ⟨i,hi⟩) i))) := by
  rw [Design.mark,dite_eq_left hi]
  rfl

theorem mark_quiet (hs : badPlaces A p ⊆ s.S) (a : Rows W) (i : Fin l) :
    QAInterp.Quiet A p ((Arch.group k).symm ((D).mark v a i)) := by
  by_cases h : i ∈ W.s.pads
  · rw [S.mark_eq F E v a i h,MulEquiv.symm_apply_apply]
    exact good_marks A p _ hs (F.outside _)
  rw [Design.mark,dite_eq_right h,map_one]
  intro x n _
  rw [map_one]
  rfl

theorem mark_turn (pos : S.sign = true) (ok : NormalOptions F S.ht E)
    (u : F.Vertex) (j : Fin l) :
    turnAt F S.z S.ht S.sign u ((E j (u j)).τ (F.prime (u j))) =
      generator (p^(t+1)) := by
  rw [pos]
  change ((Character.rotation (layer_order F S.z S.ht u)
    ((E j (u j)).τ (F.prime (u j))))⁻¹)⁻¹ = _
  rw [inv_inv]
  exact active_rotation F S.ht u j _ (ok j _)

theorem mark_slope (pos : S.sign = true) (ok : NormalOptions F S.ht E)
    (sep : Apart F W v) (d : Boxes W) (a : Rows W) (i j : Fin l) :
    slopeAt F S.z S.ht S.sign (v 0) (alternative F W v d) ((D).mark v a i) j =
      if j = i then (W.s.matchAt a d.1 i : Coeff.O p t) else 0 := by
  by_cases hp : i ∈ W.s.pads
  · let x := a ⟨i,hp⟩
    let y := pickAt F v x i
    have ha : F.prime (v 0 i) ≠ F.prime y := apart_old F W v sep hp x
    rw [S.mark_eq F E v a i hp,slopeAt,MulEquiv.symm_apply_apply,ratio,MonoidHom.div_apply,
      turn_omitted F _ _ _ _ _ y ha,div_one]
    by_cases eq : j = i
    · subst j
      have he : alternative F W v d i = pickAt F v (d.1 ⟨i,hp⟩) i := dite_eq_left hp
      rw [ite_eq_left rfl,Split.matchAt,dite_eq_left hp]
      by_cases same : x = d.1 ⟨i,hp⟩
      · let w := face F (v 0) (alternative F W v d) {i}
        have ey : pickAt F v (a ⟨i,hp⟩) i = w i := by
          change y = face F (v 0) (alternative F W v d) {i} i
          rw [face,ite_eq_left (mem_singleton_self _),he,← same]
        rw [ey,S.mark_turn F E pos ok w i,digit_gen,ite_eq_left same,Int.cast_one]
      have ne : F.prime (face F (v 0) (alternative F W v d) {i} i) ≠ F.prime y := by
        rw [face,ite_eq_left (mem_singleton_self _),he]
        exact apart_new F W v sep hp (Ne.symm same)
      rw [turn_omitted F _ _ _ _ _ y ne,digit_one,ite_eq_right same,Int.cast_zero]
    have ne : F.prime (face F (v 0) (alternative F W v d) {j} i) ≠ F.prime y := by
      simpa only [face,mem_singleton,ite_eq_right (Ne.symm eq)] using ha
    rw [turn_omitted F _ _ _ _ _ y ne,digit_one,ite_eq_right eq]
  rw [Design.mark,dite_eq_right hp,slopeAt,map_one,map_one,digit_one]
  simp [Split.matchAt,hp]

end Shape
end QAProbe.Native
#print axioms QAProbe.Native.Shape.mark_eq
#print axioms QAProbe.Native.Shape.mark_quiet
#print axioms QAProbe.Native.Shape.mark_turn
#print axioms QAProbe.Native.Shape.mark_slope
