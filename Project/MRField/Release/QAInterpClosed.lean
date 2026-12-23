import MRField.Release.QAInterpPrimitive
import MRChecks.Stable

/-! A closed face of the character grid provides the integral
coefficient identities, including the top identity of that face.
The face can be a proper subface of a punctured grid. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace QAInterp
open MRField MRField.Orbit MRChecks.Power MRChecks.Raw MRChecks.Interpolation
open MRChecks.Action Finset SAV
open scoped Classical

theorem exact_coeff {ι R P : Type} [CommRing R] [DecidableEq ι]
    [AddCommGroup P] [Module R P] (π : R) (reg : regular π P)
    (D : Finset ι) (a : ι → R) (A : Module.End R P)
    (X Y Z : Finset ι → P)
    (test : ∀ S ⊆ D, factor π a S D.toList • A (eval π X S) -
      eval π Y S + eval π Z S = 0)
    (H : Finset ι) (hh : H ⊆ D) :
    act π a D.toList (fun I => A (X I)) H = Y H - Z H := by
  let W := act π a D.toList (fun I => A (X I))
  have hz := coeff_zero π (fun n x eq => reg n (eq.trans (smul_zero _).symm))
    (fun I => W I - Y I + Z I) H (fun S hs => by
      rw [linear,show W = _ from rfl,eval_act,apply_map]
      exact test S (hs.trans hh))
  exact sub_eq_zero.mp (by rw [sub_sub_eq_add_sub,add_sub_right_comm]; exact hz)

variable {k : Type} [Field k] [NumberField k] {A : AbVar k}
    {p t l : ℕ} [hp : Fact p.Prime]

/-- A closed collection of vertices with its §5 polynomial. The base B
need not be empty and the grid size may vary through a family. -/
structure ClosedFace (A : AbVar k) (p t l : ℕ) [Fact p.Prime] where
  m : ℕ
  M : ℕ
  grid : Grid k p m t l M
  u : Fin l → Fin M
  v : Fin l → Fin M
  side : Bool
  shift : Trace A p t
  B : Finset (Fin l)
  D : Finset (Fin l)
  dis : Disjoint B D
  raw : GK k → Finset (Fin l) → Trace A p t
  hit : ∀ S ⊆ D, atLayer A p t (m+1) (grid.χ (vertex u v (B ∪ S)))
  read : ∀ g, ∀ S ⊆ D, eval (Coeff.pi p t) (raw g) S =
    shifted grid u v (actSign p t side) (actionOn A p t) (values A grid u v side)
      shift (B ∪ S) g

namespace ClosedFace
variable (C : ClosedFace A p t l)
local notation "π" => Coeff.pi p t
local notation "σ" => actSign p t C.side

def a (g : GK k) := slope C.grid C.u C.v σ g
def w (g : GK k) := weight C.grid C.u C.v σ C.B g

abbrev X := shifted C.grid C.u C.v σ (actionOn A p t)
  (values A C.grid C.u C.v C.side) C.shift

theorem integral (H : Finset (Fin l)) (hh : H ⊆ C.D) :
    diff C.X C.B H = π^#H • (fun g => C.raw g H) := by
  refine diff_of_eval π C.X C.B H (C.dis.mono_right hh) (fun S g => C.raw g S) ?_
  intro S hs
  funext g
  simpa only [eval,Finset.sum_apply,Pi.smul_apply] using C.read g S (hs.trans hh)

theorem primitive : ∃ g, C.raw g ∅ ∉ multiples π 2 (Trace A p t) := by
  obtain ⟨g,hg⟩ := shifted_primitive A C.grid C.u C.v C.side C.shift _ (C.hit ∅ (empty_subset _))
  have he := C.read g ∅ (empty_subset _)
  simp only [eval,powerset_empty,sum_singleton,card_empty,pow_zero,one_smul] at he
  exact ⟨g,he.symm ▸ hg⟩

theorem unit_w (g : GK k) : IsUnit (C.w g) :=
  (Group.isUnit _).map (scalar p t)

theorem unit_a (g : GK k) (i : Fin l) : IsUnit (1+π*C.a g i) := by
  rw [a,slope,digit_eq]
  exact (Group.isUnit _).map (scalar p t)

theorem vertex_eq (g h : GK k) (H : Finset (Fin l)) (hh : H ⊆ C.D) :
    factor π (C.a g) H C.D.toList • (C.w g • actionOn A p t g)
      (eval π (C.raw h) H) - eval π (C.raw (g*h)) H + eval π (C.raw g) H = 0 := by
  have he := action C.grid C.u C.v σ C.B H (C.dis.mono_right hh) C.D.toList
    C.D.nodup_toList (by simpa using hh) g
  have hc : Cross C.grid C.u C.v σ (actionOn A p t) (C.B ∪ H)
      (values A C.grid C.u C.v C.side (C.B ∪ H)) := by
    rw [values,point,dite_eq_left (C.hit H hh)]
    exact kummer_cross A _
  have eq := shifted_cross C.grid C.u C.v σ (actionOn A p t) _ C.shift _ hc g h
  rw [C.read _ _ hh,C.read _ _ hh,C.read _ _ hh,eq]
  simp only [w,a,base,LinearMap.smul_apply,← mul_smul,he]
  abel

theorem coefficient_eq (g h : GK k) (H : Finset (Fin l)) (hh : H ⊆ C.D) :
    act π (C.a g) C.D.toList (fun I => C.w g • actionOn A p t g (C.raw h I)) H =
      C.raw (g*h) H - C.raw g H :=
  exact_coeff π (regular_tate _ _ _) C.D (C.a g) (C.w g • actionOn A p t g)
    (C.raw h) (C.raw (g*h)) (C.raw g) (C.vertex_eq g h) H hh

end ClosedFace
end QAInterp
#print axioms QAInterp.exact_coeff
#print axioms QAInterp.ClosedFace.integral
#print axioms QAInterp.ClosedFace.primitive
#print axioms QAInterp.ClosedFace.unit_w
#print axioms QAInterp.ClosedFace.unit_a
#print axioms QAInterp.ClosedFace.vertex_eq
#print axioms QAInterp.ClosedFace.coefficient_eq
