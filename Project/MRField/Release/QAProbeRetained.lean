import MRField.Release.QACornerLoci

/-! The regularity checks needed by the old primitive only involve
the old sites. Allow a fixed coordinate outside I and either of the
two actual options for each index in I. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 8000
namespace QAProbe.Ledger
open QACorner QACorner.Sites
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

variable (S : Set (FinPlace (number K)))

include carry₁ carry₂ qx qy sx sy dx dy in
theorem retained (many : I.Nonempty)
    (sites : ∀ w : S, ConstantAt z I η (standard w.val) ∨
      ∃ j ∈ I, Moving A z I η (1+max l t) (standard w.val) j)
    (cups : ∀ w : S, Cups A η hc ht f killed left right q u X Z (standard w.val)) :
    X.oldPlaces f killed Z S := by
  refine X.retained_of_regular f killed Z S ?_
  intro w
  rcases sites w with same | ⟨j,hj,move⟩
  · exact ⟨_,_,stationary A η hc ht f killed left right q u X Z dx dy
      (prime := w.val.resPrime) (pointAt w.val) many same (cups w)⟩
  exact ⟨_,_,varying A η hc ht f killed left right carry₁ carry₂ q u X Z qx qy sx sy
    dx dy (prime := w.val.resPrime) (pointAt w.val) j hj move (cups w)⟩

end QAProbe.Ledger
#print axioms QAProbe.Ledger.retained
