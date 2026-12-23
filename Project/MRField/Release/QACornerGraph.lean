import MRField.Release.QACornerOldSupport
import MRField.Release.QACornerOldSites

/-!
# The split-place graph from the local crossed law

The action of the selected inertia element differs from the identity
by π times a unit. At every local element the corresponding difference
has image in π times the lattice. The crossed law and vanishing on the
untwisted inertia kernel then give the integral graph, for either sign.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace QACorner
open Finset MRChecks MRChecks.Faces MRChecks.Interpolation MRChecks.Power
variable {A R U : Type} [Group A] [CommRing R] [AddCommGroup U] [Module R U]
    {π : R} {a : A} {L P : Submodule R (A → U)}

/-- An integral test at one tame generator. The vanishing test is only
on commutators of this generator, where the character is trivial. -/
structure Rotation (π : R) (a : A) (P : Submodule R (A → U)) where
  act : A → Module.End R U
  d : Rˣ
  inertia : ∀ x, act a x - x = π • ((d : R) • x)
  split : ∀ g x, ∃ w, act g x - x = π • w
  crossed : ∀ x ∈ P, ∀ g t, x (g*t) = x g + act g (x t)
  quiet : ∀ x ∈ P, ∀ g, x ((a*g)⁻¹*(g*a)) = 0

namespace Rotation
variable (r : Rotation π a P)

theorem graph {x : A → U} (hx : x ∈ P) (g : A) :
    r.act g (x a) - x a = π • ((r.d : R) • x g) := by
  have e := r.crossed x hx (a*g) ((a*g)⁻¹*(g*a))
  rw [mul_inv_cancel_left,r.quiet x hx,map_zero,add_zero,
    r.crossed x hx g a,r.crossed x hx a g] at e
  rw [← r.inertia,sub_eq_sub_iff_add_eq_add,add_comm (r.act g _),add_comm (r.act a _)]
  exact e

include r in
theorem power (reg : regular π U) {x : A → U} (hx : x ∈ P) {n : ℕ}
    (small : x a ∈ multiples π n U) : ∃ w : A → U, x = π^n • w := by
  obtain ⟨u,hu⟩ := small
  choose w hw using fun g => r.split g u
  refine ⟨fun g => ((r.d⁻¹ : Rˣ) : R) • w g,?_⟩
  funext g
  have e := r.graph hx g
  rw [hu,map_smul,← smul_sub,hw,smul_comm (π^n) π] at e
  have cancel : Function.Injective (fun v : U => π • v) := by simpa using reg 1
  have t : π^n • w g = (r.d : R) • x g := cancel e
  rw [Pi.smul_apply,smul_comm (π^n),t,← mul_smul,Units.inv_mul,one_smul]

include r in
theorem transverse (reg : regular π U) (zero : ∀ x ∈ L, x a = 0) : Transverse π L P := by
  apply Faces.symmetry
  intro x hx y hy
  have e := zero _ hy
  rw [Pi.add_apply,Pi.smul_apply,add_eq_zero_iff_eq_neg] at e
  have m : x a ∈ multiples π 1 U := ⟨-y a,by rw [e,pow_one,smul_neg]⟩
  obtain ⟨w,hw⟩ := r.power reg hx m
  exact ⟨w,by rwa [pow_one] at hw⟩

include r in
theorem active (reg : regular π U) (zero : ∀ x ∈ L, x a = 0) : Transverse π P L :=
  Faces.symmetry (r.transverse reg zero)

end Rotation

variable {ι G : Type} [Group G] [DecidableEq ι] {z : ι} {J : Finset ι}
    {F : Facets π z J G U} (τ : A → G)

/-- High agreement and a zero first digit at a single generator imply
high agreement and a zero first digit on the whole ramified local face. -/
theorem Facets.old_graph (r : Rotation π a L) (d : F.OldFixed τ L)
    (h : F.OldSilent (τ a)) (g : A) : F.OldSilent (τ g) := by
  let X := F.atSite τ
  let v := eval π X ∅
  have hv : v ∈ L := d.2 ∅ (empty_subset J)
  obtain ⟨c,hc,h⟩ := h
  have one : v a - c ∈ multiples π (#J+1) U := by
    rw [show v a = eval π (F.raw (τ a)) ∅ from F.eval_at τ ∅ a]
    exact h _ (empty_subset J)
  have first : v a ∈ multiples π 1 U := by
    simpa using (multiples π 1 U).add_mem (weaken π (by omega : 1 ≤ #J+1) one) hc
  obtain ⟨w,hw⟩ := r.power F.regular hv first
  refine ⟨v g,⟨w g,congrFun hw g⟩,?_⟩
  intro I hi
  have near : (eval π X I - v) a ∈ multiples π (#J+1) U := by
    rw [Pi.sub_apply,show eval π X I a = _ from F.eval_at τ I a]
    simpa only [sub_sub_sub_cancel_right] using
      (multiples π (#J+1) U).sub_mem (h I hi) one
  obtain ⟨b,hb⟩ := r.power F.regular (L.sub_mem (d.2 I hi) hv) near
  rw [← F.eval_at τ]
  exact ⟨b g,congrFun hb g⟩

end QACorner
#print axioms QACorner.Rotation.graph
#print axioms QACorner.Rotation.power
#print axioms QACorner.Rotation.transverse
#print axioms QACorner.Facets.old_graph
