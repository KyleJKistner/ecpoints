import MRField.Release.QACornerPrimary
import MRField.Release.QACornerBoundary

/-!
# Returning through a chosen constituent

A return endomorphism need only be realized to each finite precision.
The endomorphism on the local geometric group can depend on that
precision and commute just with the chosen local action.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace QACorner
open MRField MRScout.Lattice
variable {A M N V B G : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup V]
    [AddCommGroup B] [Group G] [TopologicalSpace G]
    {D : AddMonoid.End M} {E : AddMonoid.End N} {F : AddMonoid.End V}
    {p l : ℕ}
local notation "X" => AddCommGroup.primaryComponent M p
local notation "j" => AddSubgroup.subtype (AddCommGroup.primaryComponent M p)
local notation "op" => Primary.operator p D

def LocalRule.Returns (d : LocalRule D A) (p : ℕ) (R : AddMonoid.End (AddCommGroup.primaryComponent M p)) :=
  ∀ n (x : A → AddCommGroup.primaryComponent M p), (∀ i, (Primary.operator p D ^ n) (x i) = 0) →
    (fun i => (x i).val) ∈ d.test → (fun i => (R (x i)).val) ∈ d.test

namespace BoundaryData
variable [Group A] {δ : AddMonoid.End B} {ρ : DiscreteAction G B}
    (d : BoundaryData D δ ρ A) (R : AddMonoid.End (AddCommGroup.primaryComponent M p))

def Realized : Prop :=
  ∀ n : ℕ, ∃ Z : AddMonoid.End B, ρ.stable Z ∧
    ∀ x : X, (op^n) x = 0 → d.embed ((R x).val) = Z (d.embed x.val)

theorem returns (hr : d.Realized R) : d.rule.Returns p R := by
  intro n x k h
  obtain ⟨b,hb⟩ := h
  obtain ⟨Z,hZ,e⟩ := hr n
  exact ⟨Z b,fun i =>
    (e (x i) (k i)).trans ((congrArg Z (hb i)).trans (ρ.boundary_map hZ b _).symm)⟩

end BoundaryData

namespace LocalRule
variable {ρ : DiscreteAction G M} {a : ℕ} (r : Ramified ρ D p a)
    (d : LocalRule D A) (s : Scale (Primary.operator p D) E l)
    (u : N →+ V) (comm : ∀ x, u (E x) = F (u x))

def through : LocalRule F A :=
  (d.primary r).push (u.comp s.out)
    (fun x => (congrArg u (s.forward x)).trans (comm _))

theorem returned (hr : d.Returns p (s.back.comp s.out)) {x : A → V}
    (h : x ∈ (d.through r s u comm).test) :
    ∃ y : A → N, (∀ g, u (y g) = x g) ∧ (fun g => (s.back (y g)).val) ∈ d.test := by
  obtain ⟨n,z,hz,k,eq⟩ := (d.primary_image r (u.comp s.out)
    (fun x => (congrArg u (s.forward x)).trans (comm _))).mp h
  exact ⟨s.out ∘ z,eq,hr n z k hz⟩

theorem through_mem {n : ℕ} {x : A → X} (hx : j ∘ x ∈ d.test)
    (k : ∀ g, (op^n) (x g) = 0) : u ∘ s.out ∘ x ∈ (d.through r s u comm).test :=
  d.primary_shadow r (u.comp s.out) (fun v => (congrArg u (s.forward v)).trans (comm _)) hx k

end LocalRule
end QACorner
#print axioms QACorner.BoundaryData.returns
#print axioms QACorner.LocalRule.through
#print axioms QACorner.LocalRule.returned
#print axioms QACorner.LocalRule.through_mem
