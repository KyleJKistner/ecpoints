import MRField.Release.QAInterpCut

/-! The normalized constituent table on a second integral lattice.
Only membership of the actual alternating differences has to be
checked. The vertices, actions and continuity follow. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace QAInterp.Cut
open MRField MRField.Orbit MRChecks.Power MRChecks.Interpolation MRChecks.Raw
open MRChecks.Action Finset SAV Filter
open scoped Classical
variable {k : Type} [Field k] [NumberField k] {p m t l M h e : ℕ} [hp : Fact p.Prime]
    {F : Grid k p m t l M} {u v : Fin l → Fin M} {b : Bool}
    {V P : Type} [AddCommGroup V] [Module (Coeff.O p t) V]
    [AddCommGroup P] [Module (Coeff.O p t) P]
    {ρ : GK k →* Module.End (Coeff.O p t) V}
    {x : Finset (Fin l) → GK k → V} {c : V}
    {j : Fin l} {J : Finset (Fin l)}
    (C : Cut F u v b ρ x c j J)
    (inc : P →ₗ[Coeff.O p t] V)
    (ρ' : GK k →* Module.End (Coeff.O p t) P)
local notation "π" => Coeff.pi p t
local notation "σ" => actSign p t b
local notation "D" => insert j J
local notation "X" => shifted F u v σ ρ x c

structure Realizes (h : ℕ) (Z : QACorner.Facets (Coeff.pi p t) j J (GK k) P) : Prop where
  slope_eq : Z.a = slope F u v (actSign p t b)
  base_eq : Z.base = base F u v (actSign p t b) ρ' ∅
  coeff : ∀ g, ∀ H ⊆ insert j J, C.raw g H = Coeff.pi p t ^ h • inc (Z.raw g H)
  other : ∀ g H, ¬ H ⊆ insert j J → Z.raw g H = 0

theorem to_lattice (inj : Function.Injective inc) (stable : ∀ g y, inc (ρ' g y) = ρ g (inc y))
    (fits : Scaled.Fits π h LinearMap.id inc X D) :
    ∃ Z : QACorner.Facets π j J (GK k) P, C.Realizes inc ρ' h Z := by
  obtain ⟨z,missing,eq,_,other⟩ :=
    Scaled.lift_raw π h LinearMap.id inc X D C.reg C.raw C.read C.missing fits
  let β := base F u v σ ρ ∅
  let γ := base F u v σ ρ' ∅
  have he (g : GK k) (y : P) : inc (γ g y) = β g (inc y) := by
    simp only [γ,β,base,LinearMap.smul_apply,map_smul,stable]
  have eq' (g r : GK k) (H : Finset (Fin l)) (hh : H ⊂ D) :
      factor π (slope F u v σ g) H (j::J.toList) • γ g (eval π (z r) H) -
        eval π (z (g*r)) H + eval π (z g) H = 0 :=
    Scaled.equation LinearMap.id inc C.reg inj D C.raw z eq β β γ (fun _ _ => rfl)
      he g r H (Finset.ssubset_iff_subset_ne.mp hh).1 _ (C.equation g r H hh)
  refine ⟨⟨C.out,Scaled.regular_sub inc C.reg inj,slope F u v σ,law F u v σ,γ,z,missing,?_⟩,
    rfl,rfl,eq,other⟩
  intro g r H hh
  rw [eq' g r H hh]
  exact Submodule.zero_mem _

namespace Realizes
variable {C inc ρ'} {Z : QACorner.Facets (Coeff.pi p t) j J (GK k) P}
    (R : C.Realizes inc ρ' h Z)
include R

theorem evaluation (g : GK k) (H : Finset (Fin l)) (hh : H ⊆ D) :
    eval π (C.raw g) H = π^h • inc (eval π (Z.raw g) H) :=
  Scaled.evaluation LinearMap.id inc D C.raw Z.raw R.coeff g H hh

theorem proper (g : GK k) (H : Finset (Fin l)) (hh : H ⊂ D) :
    X H g = π^h • inc (eval π (Z.raw g) H) :=
  (C.read g H hh).symm.trans (R.evaluation g H (Finset.ssubset_iff_subset_ne.mp hh).1)

theorem continuous (inj : Function.Injective inc)
    (inside : ∀ z : V, π^e • z ∈ LinearMap.range inc)
    (cont : C.facets.continuous) : Z.continuous := by
  intro H hh q g
  filter_upwards [cont H hh (h+(q+e)) g] with g' he
  refine scaled_digits C.reg LinearMap.id inc inj inside (le_refl (h+(q+e))) he ?_
  have hs := (Finset.ssubset_iff_subset_ne.mp hh).1
  change eval π (C.raw g') H - eval π (C.raw g) H = _
  rw [R.evaluation g' _ hs,R.evaluation g _ hs,map_sub,smul_sub]

theorem rotation (ht : t ≤ m) :
    Z.Switch (p^(m+1)) (F.χ (vertex u v {j}) / F.χ (vertex u v ∅)) :=
  facets_switch F u v ht b Z (fun g => by rw [R.slope_eq])

end Realizes
end QAInterp.Cut
#print axioms QAInterp.Cut.to_lattice
#print axioms QAInterp.Cut.Realizes.evaluation
#print axioms QAInterp.Cut.Realizes.proper
#print axioms QAInterp.Cut.Realizes.continuous
#print axioms QAInterp.Cut.Realizes.rotation
