import MRField.Poles
import MRField.Assemble

/-!
# The exact formula for the label at a uniformizer

There is no self-reading term. The S-component of each lift is given
by the fixed reference on the finite tuple of S-unit readings.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Ray
open Finset Place Idele
variable {K : Type} [Field K] [NumberField K] {m n : ℕ}
  {S D : Finset (FinPlace K)} {v : FinPlace K}

variable {u : Set Nat.Primes} {ψ : Hecke K} {x : Idele K}

variable {w : FinPlace K} {α : Kˣ} {s : Section S n}
  {E : Finset (SUnits K u)} {y : Packet n K}

def cross (v : FinPlace K) (α : Kˣ) (a : Letter n w) :=
  if w = v then (1 : qbar) else symbol a α

theorem cross_apply (s : Section S n) (hv : v ∉ S) (h : Pole S v α)
    (hw : w ∉ S) (a : Letter n w) :
    s.lift w a (omitAt v α) = s.lift w a (part S (diag α)) * cross v α a := by
  obtain ⟨hψ,he⟩ := s.ok w hw a
  rw [one_outside hw hψ (omit_level h),he,part_omit hv,cross]
  congr 1
  split
  · rename_i hwv
    subst w
    have hz : (⟨omitAt v α v.place,mem_level.mp (omit_level h) v.place (mt in_region.mp hv)⟩ :
        v.place.subgroup) = 1 := Subtype.ext (omit_same v α)
    rw [hz,map_one]
  rename_i hwv
  rw [symbol_of_unit a (h.away w hw hwv)]
  refine congrArg a.val.val (Subtype.ext ?_)
  exact omit_other (fun he => hwv (Place.fin.inj he)) _

theorem s_block (hs : Adapted s E) (hd : Disjoint y.1 S) (ψ : Hecke K) (x : Idele K) :
    s.assemble (ψ,y) (part S x) = ψ (part S x) *
      ∏ w : y.1, reference S n E (record E (y.2 w)) (part S x) := by
  rw [Section.assemble,Hecke.mul_apply,Section.combine,Hecke.prod_apply]
  exact congrArg (ψ (part S x) * ·) (prod_congr rfl fun w _ =>
    hs w.val (disjoint_left.mp hd w.property) (y.2 w) x)

theorem uniformizer_formula (s : Section S n) (hv : v ∉ S) (h : Pole S v α)
    (hψ : ψ ∈ allowed S n) (hd : Disjoint y.1 S) :
    label v α (s.assemble (ψ,y)) =
      (s.assemble (ψ,y) (part S (diag α)) * ∏ w : y.1, cross v α (y.2 w))⁻¹ := by
  rw [label_inv,Section.assemble,Hecke.mul_apply,Hecke.mul_apply,
    no_outside hψ (omit_level h),part_omit hv,Section.combine,
    Hecke.prod_apply,Hecke.prod_apply,mul_assoc,← prod_mul_distrib]
  exact congrArg Inv.inv (congrArg (ψ (part S (diag α)) * ·) (prod_congr rfl fun w _ =>
    cross_apply s hv h (disjoint_left.mp hd w.property) (y.2 w)))

theorem outgoing (hs : Adapted s E) (hv : v ∉ S) (h : Pole S v α) (hw : w ∉ S)
    (hne : w ≠ v) (a : Letter n w)
    (ha : ∀ e ∈ E, symbol a e.val = 1) :
    label v α (s.lift w a) = (symbol a α)⁻¹ := by
  rw [label_inv,cross_apply _ hv h hw,hs.silent hw ha,cross,ite_eq_right hne,one_mul]

end Ray
end MRField
#print axioms MRField.Ray.uniformizer_formula
#print axioms MRField.Ray.outgoing
