import MRField.Release.QAInterpScaledMarks

/-! Local tests of the normalized representatives are imposed on
the embedded trace. On each proper face their common boundary test
survives division by the full power of the parameter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace QAInterp.Cut
open MRField MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open Finset SAV Filter
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p m t l M n : ℕ} [hp : Fact p.Prime]
    {A : AbVar k} {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {V : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V}
    {j : Fin l} {J : Finset (Fin l)}
    {C : Cut F u v b ρ x c j J}
    {inc : V →ₗ[Coeff.O p t] Trace A p t}
local notation "π" => Coeff.pi p t
local notation "σ" => actSign p t b
local notation "D" => insert j J
local notation "X" => shifted F u v σ ρ x c
local notation "φ" => atVertex F u v b

/-- The global condition asks only for an ordinary point divisor at
each level, separately. It may vary with level and vertex. -/
structure OnTrace (_C : Cut F u v b ρ x c j J) (inc : V →ₗ[Coeff.O p t] Trace A p t) : Prop where
  inj : Function.Injective inc
  equivariant : ∀ g y, inc (ρ g y) = actionOn A p t g (inc y)
  reflects : ∀ y q, inc y ∈ multiples (Coeff.pi p t) q (Trace A p t) →
    y ∈ multiples (Coeff.pi p t) q V
  global : ∀ H ⊂ insert j J, (fun g => inc (x H g)) ∈
    conditions A (fun _ : Unit => Set.univ) (fun _ => atVertex F u v b H)

namespace OnTrace
variable (T : C.OnTrace inc) {W : Type} (places : W → Set (GK k))
    (ψ : W → GK k → Indices p t)
include T

theorem vertex (H : Finset (Fin l)) (hh : H ⊂ D)
    (agree : ∀ i, ∀ g ∈ places i, φ H g = ψ i g) :
    (fun g => inc (X H g)) ∈ conditions A places ψ := by
  have hv : (fun g => inc (x H g)) ∈ conditions A places ψ := by
    intro n
    refine ⟨(T.global H hh n).1,fun w => ?_⟩
    obtain ⟨y,hy⟩ := (T.global H hh n).2 ()
    exact ⟨y,fun g hg => by rw [← agree w g hg]; exact hy g (Set.mem_univ _)⟩
  have hd := boundary_conditions A places ψ (φ H) (signed_lc _ _ _) agree (inc c)
  have he : (fun g => inc (X H g)) = π • (fun g => inc (x H g)) -
      (fun g => scalar p t (φ H g)⁻¹ • actionOn A p t g (inc c) - inc c) := by
    funext g
    change inc (π • x H g - scalar p t (φ H g)⁻¹ • ρ g c + c) = _
    rw [map_add,map_sub,map_smul,map_smul,T.equivariant,Pi.sub_apply,Pi.smul_apply]
    abel
  rw [he]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hv) hd

theorem divided (B H : Finset (Fin l)) (hh : B ∪ H ⊂ D)
    (agree : ∀ S ⊆ H, ∀ i, ∀ g ∈ places i, φ (B ∪ S) g = ψ i g)
    {y : GK k → V} (hy : diff X B H = π^#H • y) :
    (fun g => inc (y g)) ∈ conditions A places ψ := by
  apply conditions_sat
  refine ⟨#H,?_⟩
  have he : π^#H • (fun g => inc (y g)) = diff (fun S g => inc (X S g)) B H := by
    funext g
    simpa only [diff,Finset.sum_apply,Pi.smul_apply,map_smul,map_sum,map_zsmul] using
      (congrArg inc (congrFun hy g)).symm
  rw [he]
  apply preserves
  intro S hs
  refine T.vertex _ _ (B ∪ S) (Finset.ssubset_of_subset_of_ssubset ?_ hh) (agree S hs)
  exact union_subset subset_union_left (hs.trans subset_union_right)

theorem continuous : C.facets.continuous := by
  apply C.continuous
  intro H hh q
  have lc := T.vertex (fun _ : Unit => Set.univ) (fun _ => φ H) H hh (fun _ _ _ => rfl)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  filter_upwards [(continuous_digits A _ _ lc q).eventually_eq g] with w hw
  apply (Submodule.Quotient.eq _).mpr
  apply T.reflects
  rw [map_sub]
  exact (Submodule.Quotient.eq _).mp hw

end OnTrace
end QAInterp.Cut
#print axioms QAInterp.Cut.OnTrace.vertex
#print axioms QAInterp.Cut.OnTrace.divided
#print axioms QAInterp.Cut.OnTrace.continuous
