import MRField.Release.QACornerPush
import MRField.Release.ScoutLatPrimary

/-!
# The same tests on the p-primary points

Only the finite parameter kernels are used in taking the image in the
working lattice. Restricting to the primary component commutes with the
one-step division argument.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace QACorner.LocalRule
open MRField MRScout.Lattice
variable {A M G N : Type} [AddCommGroup M] [AddCommGroup N] [Group G] [TopologicalSpace G]
    {D : AddMonoid.End M} {ρ : DiscreteAction G M} {p e : ℕ}
    (r : Ramified ρ D p e) (d : LocalRule D A)
local notation "X" => AddCommGroup.primaryComponent M p
local notation "j" => AddSubgroup.subtype (AddCommGroup.primaryComponent M p)
local notation "E" => Primary.operator p D

def restrict (p : ℕ) : AddSubgroup (A → AddCommGroup.primaryComponent M p) :=
  d.test.comap {
    toFun := fun x g => (x g).val
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

include r in
theorem restrict_step (n : ℕ) (x : A → X) (h : x ∈ d.restrict p)
    (k : (pointwise E ^ n) x = 0) :
    ∃ y ∈ d.restrict p, pointwise E y = x := by
  have kill : (pointwise D ^ n) (j ∘ x) = 0 := by
    funext g
    rw [pointwise_power,Function.comp_apply,← Primary.unwrap_pow,← pointwise_power,k]
    rfl
  obtain ⟨z,hz,ez⟩ := d.step n (j ∘ x) h kill
  have kz (g) : (D^(n+1)) (z g) = 0 := by
    rw [← pointwise_power,pow_succ,end_mul,ez,kill]
    rfl
  let y : A → X := fun g => ⟨z g,AddCommGroup.mem_primaryComponent.mpr
    ⟨n+1,r.killed (kz g)⟩⟩
  exact ⟨y,hz,funext fun g => Subtype.ext (congrFun ez g)⟩

def primary : LocalRule E A where
  test := d.restrict p
  closed x hx := d.closed (j ∘ x) hx
  step := d.restrict_step r

variable {F : AddMonoid.End N} (f : AddCommGroup.primaryComponent M p →+ N) (eq : ∀ x, f (Primary.operator p D x) = F (f x))

theorem primary_image {x : A → N} :
    x ∈ ((d.primary r).push f eq).test ↔
      ∃ n : ℕ, ∃ u : A → X, j ∘ u ∈ d.test ∧
        (∀ g, (E^n) (u g) = 0) ∧ ∀ g, f (u g) = x g :=
  (d.primary r).push_mem f eq

theorem primary_shadow {n : ℕ} {u : A → X} (hu : j ∘ u ∈ d.test)
    (kill : ∀ g, (E^n) (u g) = 0) :
    f ∘ u ∈ ((d.primary r).push f eq).test :=
  (d.primary_image r f eq).mpr ⟨n,u,hu,kill,fun _ => rfl⟩

end QACorner.LocalRule
#print axioms QACorner.LocalRule.restrict_step
#print axioms QACorner.LocalRule.primary
#print axioms QACorner.LocalRule.primary_image
#print axioms QACorner.LocalRule.primary_shadow
