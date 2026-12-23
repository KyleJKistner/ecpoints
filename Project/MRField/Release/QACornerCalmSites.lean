import MRField.Release.QACornerMarked
import MRField.Release.QACornerOther
import MRField.Release.QACornerOffsite
import MRField.Release.QACornerArrangement

/-! # Splitting at and away from the two marks

The support, the characters and the two chosen generators are shared
by the two working lattices. Only proper-vertex inertia tests enter.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 9300
namespace QACorner.Sites
open Finset MRField MRField.Orbit MRField.Arch MRScout MRScout.Lattice
open MRScout.Tower MRScout.Reduction MRScout.Scalar
open OAI.NumberTheory.Transcendence Arith Arith.Local Arith.CentralLift
open scoped Classical
variable {K : Type} [Field K] [NumberField K] (A : SAV.AbVar K)
    {p a : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {z : ι} {I : Finset ι}
    (η : Finset ι → SAV.GK K →* Indices p a)
    (hc : IsLocallyConstant (η (insert z I))) (ht : IsLocallyConstant (η ∅))
local notation "G" => SAV.GK K
local notation "φ" => η (insert z I)
local notation "θ" => η ∅
local notation "inv" => Reflect.locally φ hc
local notation "opp" => Reflect.locally θ ht
local notation "π" => Coeff.pi p a
local notation "K₀" => number K
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {D : AddMonoid.End M} {E : AddMonoid.End N} {c l t : ℕ}
    {P : Family D (Additive (AlgebraicClosure K)ˣ)} (f : Cover P E c)
    (killed : ∀ x : level D 1, p • x = 0)
    {α : DiscreteAction (SAV.GK K) M} {β : DiscreteAction (SAV.GK K) N}
    {L₀ : α.stable D} {H : β.stable E}
    (left : Scale (Primary.operator p (Change.D A p a K)) D l)
    (right : Scale (Primary.operator p (Change.D A p a K)) E t)
    (carry₁ : Carries left (Primary.action p (Change.model A (η (insert z I)) hc)) α)
    (carry₂ : Carries right (Primary.action p (Change.model A (η (insert z I))⁻¹ (Reflect.locally (η (insert z I)) hc))) β)
    {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (Coeff.O p a) V] [Module (Coeff.O p a) W]
    (q : Readings (Coeff.pi p a) V D) (u : Readings (Coeff.pi p a) W E)
    {C : Facets (Coeff.pi p a) z I (SAV.GK K) V}
    {C' : Facets (Coeff.pi p a) z I (SAV.GK K) W}
    (X : Projection C L₀) (Z : Projection C' H)
    (qx : q.Complete) (qy : u.Complete) (sx : q.Separates) (sy : u.Separates)
    (dx : Profile A η hc ht C left q)
    (dy : Profile A η⁻¹ (Reflect.locally (η (insert z I)) hc) (Reflect.locally (η ∅) ht) C' right u)
    {prime : Nat.Primes} (i : qbar →+* Qpbar prime.val)
local notation "P₁" => Kummer.working A φ hc left q
local notation "P₂" => Kummer.working A φ⁻¹ inv right u
local notation "P₀" => Kummer.working A θ ht left q
local notation "Q₀" => Kummer.working A θ⁻¹ opp right u
local notation "site" => point i
local notation "res" => localMap (k := K) i
local notation "dep" => (1+max l t)
open MRChecks.Interpolation MRChecks.Power
variable (S : Set (FinPlace (number K))) (o e : Point)
    {a₀ : Point.group K o} {a₁ : Point.group K e}
local notation "G₀" => Point.map K o a₀
local notation "G₁" => Point.map K e a₁
local notation "loc" => Arrangement A z I η dep S o e a₀ a₁
local notation "C₁" => Kummer.conditionsOn A φ hc S o e left q
local notation "C₂" => Kummer.conditionsOn A φ⁻¹ inv S o e right u


include carry₁ carry₂ dx dy in
theorem split_unused (ok : Good.sound A p prime) (off : UnramifiedAt z I η site) :
    Projection.Split i C L₀ ∧ Projection.Split i C' H := by
  exact ⟨Kummer.outside_split A φ hc i left carry₁ ok
      (fun g hg idx hi => dx.quiet off g hg idx (mem_insert_of_mem hi)),
    Kummer.outside_split A φ⁻¹ inv i right carry₂ ok
      (fun g hg idx hi => dy.quiet off.inverse g hg idx (mem_insert_of_mem hi))⟩

include carry₁ carry₂ dx dy in
theorem split_all (layout : loc) : ∀ y ∈ Point.places K o e, Point.place K y ∉ S →
    Projection.Split y.2 C L₀ ∧ Projection.Split y.2 C' H := by
  intro y mem out
  rcases mem with ho | he | ⟨v,vo,ve,rfl⟩
  · subst y
    exact split_mark A η hc ht left right carry₁ carry₂ q u dx dy
      (prime := o.1) o.2 layout.old_prime.good layout.anchor
  · subst y
    exact split_mark A η hc ht left right carry₁ carry₂ q u dx dy
      (prime := e.1) e.2 layout.new_prime.good layout.fresh
  rw [Point.standard_place] at out
  obtain ⟨ok,_,off⟩ := layout.outside v out vo ve
  exact split_unused A η hc ht left right carry₁ carry₂ q u dx dy
    (prime := v.resPrime) (pointAt v) ok off

end QACorner.Sites
#print axioms QACorner.Sites.split_unused
#print axioms QACorner.Sites.split_all
