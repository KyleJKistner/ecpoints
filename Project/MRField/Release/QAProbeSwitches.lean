import MRField.Release.QAProbeEndpoints
import MRField.Release.QAProbeRotation
import MRField.Release.QAInterpShifts

/-! The actual base action and all scalar switch digits on the
commutator marks. Normalization is supplied by §5 on individual options. -/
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

namespace Panel
variable (F) (j : Fin l) (ht : t ≤ m) (side : Bool) (a : F.Vertex)

def original (g : G₀) : Module.End (Coeff.O p t) (Trace A p t) :=
  scalar p t (turnAt F j ht side a ((Arch.group k).symm g)) •
    actionOn A p t ((Arch.group k).symm g)

theorem original_quiet (D : Marks k) (hs : badPlaces A p ⊆ s.S)
    {i : Fin l} (y : F.OptionAt i) (hm : F.prime (a i) ≠ F.prime y) (x : Trace A p t) :
    original F j ht side a (Arch.group k (D.τ (F.prime y))) x = x := by
  rw [original,MulEquiv.symm_apply_apply,turn_omitted F j ht side a D y hm,map_one,one_smul]
  exact quiet_rep A _ (good_marks A p D hs (F.outside y)) x

theorem original_one (x : Trace A p t) : original F j ht side a 1 x = x := by
  rw [original,map_one,map_one,map_one,map_one,one_smul]
  rfl

end Panel
namespace ReadingPlan
variable (P : ReadingPlan A m t W) (F) (v : Fin 3 → F.Vertex)

def Rotates : Prop := ∀ i ∈ W.s.pads, ∀ b : Boxes W,
    turnAt F P.z P.ht P.red.sign (face F (v 0) (alternative F W v b) {i})
      (P.marks.τ (F.prime (alternative F W v b i))) = generator (p^(t+1))

theorem mark_base (hs : badPlaces A p ⊆ s.S) (apart : Apart F W v)
    (side : Bool) (u : Rows W) (i : Fin l) (x : Trace A p t) :
    original F P.z P.ht side (v 0) (P.mark F v u i) x = x := by
  rw [mark,marksAt]
  split
  · rename_i hi
    exact original_quiet _ _ _ _ _ _ hs _ (apart_old F W v apart hi _) x
  exact original_one _ _ _ _ _ x

theorem mark_slope (apart : Apart F W v) (gen : P.Rotates F v)
    (b : Boxes W) (u : Rows W) (i j : Fin l) :
    slopeAt F P.z P.ht P.red.sign (v 0) (alternative F W v b) (P.mark F v u i) j =
      if j = i then (W.s.matchAt u b.1 i : Coeff.O p t) else 0 := by
  by_cases hp : i ∈ W.s.pads
  · let x := u ⟨i,hp⟩
    let y := pickAt F v x i
    have ha : F.prime (v 0 i) ≠ F.prime y := apart_old F W v apart hp x
    have hm : P.mark F v u i = Arch.group k (P.marks.τ (F.prime y)) :=
      dite_eq_left hp
    rw [hm,slopeAt,MulEquiv.symm_apply_apply,ratio,MonoidHom.div_apply,
      turn_omitted F _ _ _ _ _ y ha,div_one]
    by_cases eq : j = i
    · subst j
      have he : alternative F W v b i = pickAt F v (b.1 ⟨i,hp⟩) i :=
        dite_eq_left hp
      rw [ite_eq_left rfl,Split.matchAt,dite_eq_left hp]
      by_cases same : x = b.1 ⟨i,hp⟩
      · have ey : y = alternative F W v b i := by rw [he,← same]
        rw [ey,gen i hp b,digit_gen,ite_eq_left same,Int.cast_one]
      have ne : F.prime (face F (v 0) (alternative F W v b) {i} i) ≠ F.prime y := by
        rw [face,ite_eq_left (mem_singleton_self _),he]
        exact apart_new F W v apart hp (Ne.symm same)
      rw [turn_omitted F _ _ _ _ _ y ne,digit_one,ite_eq_right same,Int.cast_zero]
    have ne : F.prime (face F (v 0) (alternative F W v b) {j} i) ≠ F.prime y := by
      simpa only [face,mem_singleton,ite_eq_right (Ne.symm eq)] using ha
    rw [turn_omitted F _ _ _ _ _ y ne,digit_one,ite_eq_right eq]
  rw [mark,marksAt,dite_eq_right hp,slopeAt,map_one,map_one,digit_one]
  simp [Split.matchAt,hp]

theorem mark_left (apart : Apart F W v) (gen : P.Rotates F v)
    (r : Coeff.O p t →+* ZMod p) (b : Boxes W) (u : Rows W) (i j : Fin l) :
    r (slopeAt F P.z P.ht P.red.sign (v 0) (alternative F W v b) (P.mark F v u i) j) =
      if j = i then (W.s.matchAt u b.1 i : ZMod p) else 0 := by
  rw [P.mark_slope F v apart gen]
  split <;> simp

theorem mark_right (apart : Apart F W v) (gen : P.Rotates F v)
    (r : Coeff.O p t →+* ZMod p) (zero : r (Coeff.pi p t) = 0)
    (b : Boxes W) (u : Rows W) (i j : Fin l) :
    r (slopeAt F P.z P.ht (!P.red.sign) (v 0) (alternative F W v b) (P.mark F v u i) j) =
      if j = i then ((-W.s.matchAt u b.1) i : ZMod p) else 0 := by
  rw [slopeAt_other F _ _ _ _ _ r zero,P.mark_left F v apart gen]
  split <;> simp

end ReadingPlan
end QAProbe
#print axioms QAProbe.Panel.original_quiet
#print axioms QAProbe.Panel.original_one
#print axioms QAProbe.ReadingPlan.mark_base
#print axioms QAProbe.ReadingPlan.mark_slope
#print axioms QAProbe.ReadingPlan.mark_left
#print axioms QAProbe.ReadingPlan.mark_right
