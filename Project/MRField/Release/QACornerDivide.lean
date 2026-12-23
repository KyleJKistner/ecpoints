import MRField.Release.QACornerCore
import MRField.Release.QACornerOptions

/-!
# Normalization after projection to a working summand

Only the proper coefficients must be divisible. Proper vertex equations
may be given exactly or with the indicated extra precision. The missing
coefficient stays zero throughout. No choice of a point at the missing
vertex enters the normalization.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace QACorner.Facets
open Finset MRChecks MRChecks.Action MRChecks.Interpolation MRChecks.Power
open Filter
variable {ι G A R U V : Type} [Group G] [DecidableEq ι] [CommRing R]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    {π : R} {z : ι} {J : Finset ι}
    {F : Facets π z J G U} {u : U →ₗ[R] V} {h : ℕ}

structure Division (F : Facets π z J G U) (u : U →ₗ[R] V) (h : ℕ) where
  reg : MRChecks.Power.regular π V
  base : G → Module.End R V
  equiv : ∀ g x, u (F.base g x) = base g (u x)
  integral : ∀ g, ∀ I ⊂ insert z J, u (F.raw g I) ∈ multiples π h V
  precision : ∀ g k, ∀ I ⊂ insert z J, u
    (factor π (F.a g) I (z::J.toList) • F.base g (eval π (F.raw k) I) -
     eval π (F.raw (g*k)) I + eval π (F.raw g) I) ∈ multiples π (h+(#J+2)) V

namespace Division
variable (d : Division F u h)

def coefficient (g : G) (I : Finset ι) :=
  if hi : I ⊂ insert z J then (d.integral g I hi).choose else 0

theorem coefficient_spec (g : G) {I : Finset ι} (hi : I ⊂ insert z J) :
    π^h • d.coefficient g I = u (F.raw g I) := by
  rw [coefficient,dite_eq_left hi]
  exact (d.integral g I hi).choose_spec.symm

theorem evaluate (g : G) {I : Finset ι} (hi : I ⊂ insert z J) :
    π^h • eval π (d.coefficient g) I = u (eval π (F.raw g) I) := by
  rw [eval,eval,smul_sum,map_sum]
  refine sum_congr rfl fun B hb => ?_
  rw [map_smul,smul_comm (π^h),d.coefficient_spec g
    (Finset.ssubset_of_subset_of_ssubset (mem_powerset.mp hb) hi)]

theorem cancel {v : V} {n : ℕ} (e : π^h • v ∈ multiples π (h+n) V) (reg : MRChecks.Power.regular π V) :
    v ∈ multiples π n V := by
  obtain ⟨w,ew⟩ := e
  rw [pow_add,mul_smul] at ew
  exact ⟨w,reg _ ew⟩

def facets : Facets π z J G V where
  out := F.out
  regular := d.reg
  a := F.a
  law := F.law
  base := d.base
  raw := d.coefficient
  missing g := by rw [coefficient,dite_eq_right (fun hi => (ssubset_iff_subset_ne.mp hi).2 rfl)]
  proper g k I hi := by
    apply cancel (h := h) _ d.reg
    rw [smul_add,smul_sub,smul_comm (π^h),← map_smul,d.evaluate k hi,
      d.evaluate (g*k) hi,d.evaluate g hi,← d.equiv,← map_smul,← map_sub,← map_add]
    exact d.precision g k I hi

theorem vertex (g : G) {I : Finset ι} (hi : I ⊂ insert z J) :
    π^h • eval π (d.facets.raw g) I = u (eval π (F.raw g) I) := d.evaluate g hi

theorem continuous [TopologicalSpace G] (cont : F.continuous) : d.facets.continuous := by
  intro I hi
  apply adic_sat d.reg h
  intro n g
  filter_upwards [cont I hi n g] with k hk
  obtain ⟨x,hx⟩ := hk
  refine ⟨u x,?_⟩
  rw [Pi.smul_apply,Pi.smul_apply,d.vertex k hi,d.vertex g hi,← map_sub,hx,map_smul]

theorem site (τ : A → G) {C : Submodule R (A → V)} (sat : Faces.Sat π C)
    {I : Finset ι} (hi : I ⊂ insert z J)
    (hc : (fun g => u (eval π (F.raw (τ g)) I)) ∈ C) :
    eval π (d.facets.atSite τ) I ∈ C := by
  apply sat h
  have eq : π^h • eval π (d.facets.atSite τ) I = fun g => u (eval π (F.raw (τ g)) I) := by
    funext g
    rw [Pi.smul_apply,Facets.eval_at,d.vertex _ hi]
  rwa [eq]

theorem close (g : G) {I : Finset ι} (hi : I ⊂ insert z J)
    {n : ℕ} {v : V} (e : u (eval π (F.raw g) I) - π^h • v ∈ multiples π (h+n) V) :
    eval π (d.facets.raw g) I - v ∈ multiples π n V := by
  apply cancel (h := h) _ d.reg
  rwa [smul_sub,d.vertex g hi]

end Division
end QACorner.Facets
#print axioms QACorner.Facets.Division.facets
#print axioms QACorner.Facets.Division.vertex
#print axioms QACorner.Facets.Division.continuous
#print axioms QACorner.Facets.Division.site
#print axioms QACorner.Facets.Division.close
