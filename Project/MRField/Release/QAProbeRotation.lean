import MRField.Release.QAProbeAtMark

/-! Actual scalar switches on a pair of panel vertices, in the
orientation used by the left Kummer action. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6200
namespace QAProbe
open MRField MRField.Sampling MRField.Orbit QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Interpolation MRChecks.Power
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}

variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)

theorem digit_one (p t : ℕ) [Fact p.Prime] : digit (1 : Indices p t) = 0 := by
  apply mul_left_cancel₀ (pi_ne_zero p t)
  apply add_left_cancel (a := (1 : Coeff.O p t))
  rw [digit_eq,map_one,mul_zero,add_zero]

theorem digit_inverse (r : Coeff.O p t →+* ZMod p) (hr : r (Coeff.pi p t) = 0)
    (x : Indices p t) : r (digit x⁻¹) = -r (digit x) := by
  have he := congrArg r (digit_mul x⁻¹ x)
  rw [inv_mul_cancel,digit_one,map_zero,map_add,map_add,map_mul,map_mul,hr,
    zero_mul,zero_mul,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he.symm

namespace Panel
variable (j : Fin l) (ht : t ≤ m) (side : Bool) (z u v : F.Vertex)

def turnAt : SAV.GK k →* Indices p t :=
  invMonoidHom.comp (signed side (F.χ z) (layer_order F j ht z))

theorem turn_other (g : SAV.GK k) :
    turnAt F j ht (!side) z g = (turnAt F j ht side z g)⁻¹ := by
  cases side <;> simp [turnAt,signed,orientation]

theorem turn_silent (g : SAV.GK k) (hv : F.χ z g = 1) :
    turnAt F j ht side z g = 1 :=
  (congrArg Inv.inv (signed_one side (layer_order F j ht z) g hv)).trans inv_one

theorem turn_omitted (D : Marks k) {i : Fin l} (y : F.OptionAt i)
    (hn : F.prime (z i) ≠ F.prime y) :
    turnAt F j ht side z (D.τ (F.prime y)) = 1 :=
  turn_silent F j ht side z _ (omitted_character F D z y hn)

def ratio (i : Fin l) : SAV.GK k →* Indices p t :=
  turnAt F j ht side (face F u v {i}) / turnAt F j ht side u

def slopeAt (g : GK (Arch.number k)) (i : Fin l) :=
  digit (ratio F j ht side u v i ((Arch.group k).symm g))

theorem ratio_other (i : Fin l) (g : SAV.GK k) :
    ratio F j ht (!side) u v i g = (ratio F j ht side u v i g)⁻¹ := by
  simp only [ratio,MonoidHom.div_apply,turn_other]
  exact (map_div (invMonoidHom : Indices p t →* Indices p t) _ _).symm

theorem slopeAt_law (g g' : GK (Arch.number k)) (i : Fin l) :
    slopeAt F j ht side u v (g*g') i =
      slopeAt F j ht side u v g i + slopeAt F j ht side u v g' i +
        Coeff.pi p t * slopeAt F j ht side u v g i * slopeAt F j ht side u v g' i := by
  unfold slopeAt
  rw [map_mul,map_mul,digit_mul]

theorem slopeAt_other (r : Coeff.O p t →+* ZMod p) (hr : r (Coeff.pi p t) = 0)
    (g : GK (Arch.number k)) (i : Fin l) :
    r (slopeAt F j ht (!side) u v g i) = -r (slopeAt F j ht side u v g i) := by
  rw [slopeAt,ratio_other,digit_inverse r hr]
  rfl

theorem grid_slope (Y : F.Matrix M) (a b : Fin l → Fin M)
    (g : GK (Arch.number k)) (i : Fin l) :
    slopeAt F j ht side (F.corner Y a) (F.corner Y b) g i =
      QAInterp.slope (matrixGrid F j ht Y) a b (actSign p t side) ((Arch.group k).symm g) i := by
  unfold slopeAt ratio
  rw [grid_face]
  have he : F.corner Y a = F.corner Y (vertex a b ∅) := rfl
  rw [he]
  rfl

end Panel
end QAProbe
#print axioms QAProbe.digit_one
#print axioms QAProbe.digit_inverse
#print axioms QAProbe.Panel.turn_other
#print axioms QAProbe.Panel.turn_silent
#print axioms QAProbe.Panel.turn_omitted
#print axioms QAProbe.Panel.ratio_other
#print axioms QAProbe.Panel.slopeAt_law
#print axioms QAProbe.Panel.slopeAt_other
#print axioms QAProbe.Panel.grid_slope
