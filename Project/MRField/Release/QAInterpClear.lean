import MRField.Release.QAInterpFiniteTarget

/-! Clearing the denominator of the lattice inclusion gives a single
linear map on the full trace. This map is independent of the shifts,
character choices, interpolation indices, and Galois element. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
namespace QAInterp.Transport
open MRField MRField.Orbit MRChecks.Power
open scoped Classical

variable {k : Type} [Field k] {A : SAV.AbVar k} {p t d e : ℕ} [hp : Fact p.Prime]
    {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]
    (T : Transport A p t V P)
    (inside : ∀ z : V, Coeff.pi p t ^ e • z ∈ LinearMap.range T.inc)
    (image : ∀ z : V, Coeff.pi p t ^ d • z ∈ LinearMap.range T.f)
local notation "π" => Coeff.pi p t

def clear : Trace A p t →ₗ[Coeff.O p t] P where
  toFun x := (inside (T.f x)).choose
  map_add' x y := by
    apply T.inj
    rw [map_add T.inc,(inside _).choose_spec,(inside _).choose_spec,(inside _).choose_spec,
      map_add,smul_add]
  map_smul' a x := by
    apply T.inj
    rw [map_smul T.inc,(inside _).choose_spec,(inside _).choose_spec,map_smul,
      RingHom.id_apply,smul_comm]

theorem inc_clear (x : Trace A p t) : T.inc (T.clear inside x) = π^e • T.f x :=
  (inside _).choose_spec

theorem clear_iff (x : Trace A p t) (y : P) (h : ℕ) :
    T.clear inside x = π^(e+h) • y ↔ T.f x = π^h • T.inc y := by
  rw [← T.inj.eq_iff,T.inc_clear,map_smul,pow_add π,mul_smul]
  exact (T.reg e).eq_iff

include image in
theorem clear_full (y : P) : ∃ x, T.clear inside x = π^(e+d) • y := by
  obtain ⟨x,hx⟩ := image (T.inc y)
  exact ⟨x,(T.clear_iff inside x y d).mpr hx⟩

theorem clear_action (g : SAV.GK k) (x : Trace A p t) :
    T.act g (T.clear inside x) = T.clear inside (actionOn A p t g x) := by
  apply T.inj
  rw [T.stable,T.inc_clear,T.inc_clear,T.project,map_smul]

theorem clear_twist (a : SAV.GK k → Coeff.O p t) (g : SAV.GK k) (x : Trace A p t) :
    T.twist a g (T.clear inside x) = T.clear inside (a g • actionOn A p t g x) := by
  change a g • T.act g (T.clear inside x) = _
  rw [T.clear_action,map_smul]

include image in
theorem quiet (g : SAV.GK k) (hg : Quiet A p g) (x : P) : T.act g x = x := by
  apply T.inj
  rw [T.stable]
  refine T.extend_eq image (T.ambient g) LinearMap.id ?_ (T.inc x)
  intro z
  rw [← T.project,quiet_rep A g hg]
  rfl

end QAInterp.Transport
#print axioms QAInterp.Transport.inc_clear
#print axioms QAInterp.Transport.clear_iff
#print axioms QAInterp.Transport.clear_full
#print axioms QAInterp.Transport.clear_action
#print axioms QAInterp.Transport.clear_twist
#print axioms QAInterp.Transport.quiet
