import MRField.Release.QAProbeSwitches
import MRField.Release.QAProbeDifference

/-! The vertex representation and the crossed equation on the actual
panel. The zero value used off the favorable set is also crossed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 6200
namespace QAProbe
open MRField MRField.Sampling MRField.Orbit QAInterp
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Local Finset Filter
open MRField.Primes MRField.Ray MRField.Auxiliary MRField.Primes.Cells Experiment.Axes.Panel
open MRChecks.Interpolation MRChecks.Power MRChecks.Raw
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {p m t l M : ℕ}

variable {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)

namespace Panel
variable (j : Fin l) (ht : t ≤ m) (side : Bool) (c₀ : Trace A p t)

variable (u v : F.Vertex) {B H : Finset (Fin l)} {o : Fin l}

local notation "G₀" => GK (Arch.number k)

theorem representative_cross (a : F.Vertex) (g h : G₀) :
    representative F j ht side c₀ a ((Arch.group k).symm (g*h)) =
    original F j ht side a g (representative F j ht side c₀ a ((Arch.group k).symm h)) +
      representative F j ht side c₀ a ((Arch.group k).symm g) := by
  let Y : F.Matrix 1 := fun i _ => a i
  let A₀ := matrixGrid F j ht Y
  let b : Fin l → Fin 1 := fun _ => 0
  have hc : Cross A₀ b b (actSign p t side) (actionOn A p t) ∅
      (values A A₀ b b side ∅) := by
    unfold values QAInterp.point
    split
    · exact kummer_cross A _
    intro x y
    simp
  rw [map_mul,add_comm]
  exact shifted_cross A₀ b b (actSign p t side) (actionOn A p t)
    (values A A₀ b b side) c₀ ∅ hc ((Arch.group k).symm g) ((Arch.group k).symm h)

theorem grid_weight (Y : F.Matrix M) (a b : Fin l → Fin M)
    (g : G₀) (I : Finset (Fin l)) (d : List (Fin l)) (nd : d.Nodup) (sub : I ⊆ d.toFinset) :
    MRChecks.Action.factor (Coeff.pi p t)
        (slopeAt F j ht side (F.corner Y a) (F.corner Y b) g) I d *
        scalar p t (turnAt F j ht side (F.corner Y a) ((Arch.group k).symm g)) =
      scalar p t (turnAt F j ht side
        (face F (F.corner Y a) (F.corner Y b) I) ((Arch.group k).symm g)) := by
  rw [grid_face,funext (grid_slope F j ht side Y a b g)]
  have he := QAInterp.action (matrixGrid F j ht Y) a b (actSign p t side)
    ∅ I (by simp) d nd sub ((Arch.group k).symm g)
  rw [empty_union] at he
  exact he

theorem face_weight (g : G₀) (I : Finset (Fin l)) (d : List (Fin l))
    (nd : d.Nodup) (sub : I ⊆ d.toFinset) :
    MRChecks.Action.factor (Coeff.pi p t) (slopeAt F j ht side u v g) I d *
        scalar p t (turnAt F j ht side u ((Arch.group k).symm g)) =
      scalar p t (turnAt F j ht side (face F u v I) ((Arch.group k).symm g)) := by
  let Y : F.Matrix 2 := fun i h => if h = 0 then u i else v i
  exact grid_weight F j ht side Y (fun _ => 0) (fun _ => 1) g I d nd sub

theorem face_action (g : G₀) (I : Finset (Fin l)) (d : List (Fin l))
    (nd : d.Nodup) (sub : I ⊆ d.toFinset) (x : Trace A p t) :
    MRChecks.Action.factor (Coeff.pi p t) (slopeAt F j ht side u v g) I d •
        original F j ht side u g x = original F j ht side (face F u v I) g x := by
  simp only [original,LinearMap.smul_apply,← mul_smul,face_weight F j ht side u v g I d nd sub]

variable {F j ht side c₀ u v}

theorem Integral.cross (ok : Integral F j ht side c₀ u v B)
    (g h : G₀) (d : List (Fin l)) (nd : d.Nodup) (sub : H ⊆ d.toFinset) (hh : H ⊆ B) :
    MRChecks.Interpolation.eval (Coeff.pi p t) (oldCoeff F j ht side c₀ u v (g*h)) H =
    MRChecks.Action.factor (Coeff.pi p t) (slopeAt F j ht side u v g) H d •
      original F j ht side u g (MRChecks.Interpolation.eval (Coeff.pi p t) (oldCoeff F j ht side c₀ u v h) H) +
      MRChecks.Interpolation.eval (Coeff.pi p t) (oldCoeff F j ht side c₀ u v g) H := by
  rw [ok.eval _ hh,ok.eval _ hh,ok.eval _ hh,face_action F j ht side u v g H d nd sub]
  exact representative_cross _ _ _ _ _ _ _ _

end Panel
end QAProbe

#print axioms QAProbe.Panel.representative_cross
#print axioms QAProbe.Panel.face_weight
#print axioms QAProbe.Panel.face_action
#print axioms QAProbe.Panel.Integral.cross
