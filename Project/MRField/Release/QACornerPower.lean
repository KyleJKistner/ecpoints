import MRField.Release.QACornerFactors
import MRField.Release.QACornerComponent
import MRField.Release.QACornerDivide

/-! # Removing the power used for the finite pairing

On the divisible image the last power does not change the local
test. On the integral cochain map it is exactly a power of π, so
division by that power recovers the original non-scaled coefficients.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace QACorner
open MRField MRScout.Lattice MRChecks.Power
variable {A U V M N G : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup M] [AddCommGroup N] {D : AddMonoid.End M} {E : AddMonoid.End N}
    (sur : Function.Surjective E) (b : ℕ)

theorem LocalRule.power_image (d : LocalRule D A) (f : M →+ N)
    (comm : ∀ x, f (D x) = E (f x)) :
    d.image ((E^b).comp f) = d.image f := by
  induction b with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    ext x
    constructor
    · rintro ⟨u,hu,hk,eq⟩
      have hv : (fun g => (E^k) (f (u g))) ∈ d.image f :=
        ih ▸ (show (fun g => (E^k) (f (u g))) ∈ d.image ((E^k).comp f) from
          ⟨u,hu,hk,fun _ => rfl⟩)
      have he : pointwise E (fun g => (E^k) (f (u g))) = x := by
        funext g
        rw [← eq g]
        change E ((E^k) (f (u g))) = (E^(k+1)) (f (u g))
        rw [pow_succ',end_mul]
      exact he ▸ d.image_closed f comm hv
    intro hx
    obtain ⟨v,hv,ev⟩ := d.image_step f comm hx
    rw [← ih] at hv
    obtain ⟨u,hu,hk,eq⟩ := hv
    refine ⟨u,hu,hk,fun g => ?_⟩
    change (E^(k+1)) (f (u g)) = x g
    rw [pow_succ',end_mul]
    exact (congrArg E (eq g)).trans (congrFun ev g)

variable {p t l e : ℕ} [Fact p.Prime] [Group G] [TopologicalSpace G]
  [Module (Coeff.O p t) U] [Module (Coeff.O p t) V]
  {α : DiscreteAction G M} (q : Readings (Coeff.pi p t) U D)
  (r : Readings (Coeff.pi p t) V E) (ram : Ramified α D p e)
  (s : Scale (Primary.operator p D) E l)
  (complete : r.Complete) (sep : r.Separates)
local notation "π" => Coeff.pi p t
local notation "first" => Scale.comp s (powered sur b)
local notation "out" => Readings.project q r ram s complete sep
local notation "full" => Readings.project q r ram first complete sep

theorem Readings.power_condition (d : LocalRule (Primary.operator p D) A) :
    r.condition (d.push (first).out (first).forward) =
      r.condition (d.push s.out s.forward) := by
  apply Submodule.ext
  intro x
  change (∀ n, r.value n ∘ x ∈ d.image ((E^b).comp s.out)) ↔
    ∀ n, r.value n ∘ x ∈ d.image s.out
  rw [d.power_image b s.out s.forward]

theorem Readings.power_project (x : U) : full x = π^b • out x := by
  apply sep
  intro n
  rw [project_at,r.scale,project_at]
  rfl

theorem Readings.power_mem (x : U) : full x ∈ multiples π b V :=
  ⟨out x,Readings.power_project sur b q r ram s complete sep x⟩

variable {ι : Type} [DecidableEq ι] {z : ι} {J : Finset ι}
  {F : Facets (Coeff.pi p t) z J G U}

theorem Facets.Division.unpower (div : Facets.Division F full b) (g : G)
    {I : Finset ι} (hi : I ⊂ insert z J) : div.facets.raw g I = out (F.raw g I) := by
  apply div.reg b
  exact (div.coefficient_spec g hi).trans (Readings.power_project sur b q r ram s complete sep _)

end QACorner
#print axioms QACorner.LocalRule.power_image
#print axioms QACorner.Readings.power_condition
#print axioms QACorner.Readings.power_project
#print axioms QACorner.Readings.power_mem
#print axioms QACorner.Facets.Division.unpower
