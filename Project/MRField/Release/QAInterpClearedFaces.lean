import MRField.Release.QAInterpClear

/-! A finite-precision formulation of the remaining lattice membership
test and the exact projection equations on the constructed table. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
namespace QAInterp
open MRField MRField.Sampling MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT Local NumberField Finset
open scoped Classical
open Primes Ray Auxiliary Primes.Cells Experiment.Axes.Panel
variable {k : Type} [Field k] [NumberField k] {p m t l M n d : ℕ}
  {K : IntermediateField ℚ ℂ} [NumberField K] {h : Arch.number k ≤ K}
  [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {C : Type} {c : Atom (Arch.number k) (p^(m+1)) → C}
  {a b U ε : ℝ} {x i J : ℕ} {A : SAV.AbVar k}
  {e : Experiment s c (atLayer A p t (m+1)) x U a b i J ε}
  {r : e.Axes l} (F : r.Panel e.event)
  (j : Fin l) (ht : t ≤ m) (ref : F.Vertex) (side : Bool)
  (E : ByOption F) (Y : F.Matrix M)

variable (u v : Fin l → Fin M) (J' : Finset (Fin l))

variable {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]
    (c₀ : Trace A p t) (T : Transport A p t V P) (h₀ : ℕ)

variable {F j ht ref side E Y u v J' c₀ T h₀}
local notation "G₀" => matrixGrid F j ht Y
local notation "π" => Coeff.pi p t
local notation "X" => panelShift F j ht side Y u v c₀
local notation "D" => insert j J'
variable {e₀ : ℕ}
    (inside : ∀ z : V, Coeff.pi p t ^ e₀ • z ∈ LinearMap.range T.inc)

/-- Exact depth on the unnormalized projected differences, measured
after clearing the denominator of the lattice inclusion. -/
theorem fits_cleared_iff :
    Scaled.Fits π h₀ T.f T.inc X D ↔ ∀ g, ∀ H ⊂ D,
      (Submodule.Quotient.mk (T.clear inside (diff X ∅ H g)) :
        Dig π (e₀+(#H+h₀)) P) = 0 := by
  constructor
  · intro h g H hh
    obtain ⟨x,hx⟩ := h g H hh
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,(T.clear_iff inside _ _ _).mpr hx⟩
  intro h g H hh
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp (h g H hh)
  exact ⟨x,(T.clear_iff inside _ _ _).mp hx⟩

namespace Interpolant
variable (I : Interpolant F j ht side Y u v J' c₀ T h₀)

theorem clear_source (g : SAV.GK k) (H : Finset (Fin l)) (hh : H ⊆ D) :
    T.clear inside (I.source g H) = π^(e₀+h₀) • I.raw g H :=
  (T.clear_iff inside _ _ _).mpr (I.scale g H hh)

theorem clear_evaluation (g : SAV.GK k) (H : Finset (Fin l)) (hh : H ⊂ D) :
    T.clear inside (X H g) = π^(e₀+h₀) • eval π (I.raw g) H :=
  (T.clear_iff inside _ _ _).mpr (I.evaluation g H hh)

theorem clear_total (g : SAV.GK k) :
    T.clear inside (eval π (I.source g) D) = π^(e₀+h₀) • eval π (I.raw g) D :=
  (T.clear_iff inside _ _ _).mpr (I.total g)

theorem clear_diff (g : SAV.GK k) (H : Finset (Fin l)) (hh : H ⊂ D) :
    T.clear inside (diff X ∅ H g) = π^(e₀+(#H+h₀)) • I.raw g H := by
  apply (T.clear_iff inside _ _ _).mpr
  rw [I.coefficient H hh,Pi.smul_apply,map_smul,I.scale g H (Finset.ssubset_iff_subset_ne.mp hh).1,
    pow_add π,mul_smul]

theorem raw_unique (I' : Interpolant F j ht side Y u v J' c₀ T h₀) :
    I.raw = I'.raw := by
  funext g H
  by_cases hh : H ⊆ D
  · by_cases eq : H = D
    · rw [eq,I.missing,I'.missing]
    have lt := Finset.ssubset_iff_subset_ne.mpr ⟨hh,eq⟩
    have hs := unique_raw π (regular_tate _ _ _) X D I.source I'.source I.read I'.read H lt g
    apply T.inj
    apply T.reg h₀
    exact (I.scale g H hh).symm.trans ((congrArg T.f hs).trans (I'.scale g H hh))
  rw [I.outside _ _ hh,I'.outside _ _ hh]

end Interpolant
end QAInterp
#print axioms QAInterp.fits_cleared_iff
#print axioms QAInterp.Interpolant.clear_source
#print axioms QAInterp.Interpolant.clear_evaluation
#print axioms QAInterp.Interpolant.clear_total
#print axioms QAInterp.Interpolant.clear_diff
#print axioms QAInterp.Interpolant.raw_unique
