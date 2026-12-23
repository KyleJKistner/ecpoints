import MRField.Release.QAProbeLedgerUnpower

/-! Change the right chart using just the equality of its outgoing
map. The two descriptions need not have the same inverse lift. -/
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



variable (alt : Scale (Primary.operator p (Change.D A p a K)) E t)
    (v : Point) (out : ∀ x, right.out x = alt.out x)
include out

theorem chart_condition (ψ : SAV.GK K →* Indices p a) (hs : IsLocallyConstant ψ) :
    Kummer.working A ψ hs right u v = Kummer.working A ψ hs alt u v := by
  have eq : right.out = alt.out := AddMonoidHom.ext out
  apply Submodule.ext
  intro x
  change (∀ n, u.value n ∘ x ∈ (Kummer.original A ψ hs v).image right.out) ↔
    ∀ n, u.value n ∘ x ∈ (Kummer.original A ψ hs v).image alt.out
  rw [eq]

theorem chart_cups (cp : Cups A η hc ht f killed left right q u X Z v) :
    Cups A η hc ht f killed left alt q u X Z v := by
  have hi := chart_condition A right u alt v out φ⁻¹ (Reflect.locally φ hc)
  have lo := chart_condition A right u alt v out θ⁻¹ (Reflect.locally θ ht)
  have h := cp.high
  have t := cp.top
  have y := cp.base
  rw [hi] at h t
  rw [lo] at y
  exact ⟨h,t,y⟩

end QAProbe.Ledger
#print axioms QAProbe.Ledger.chart_condition
#print axioms QAProbe.Ledger.chart_cups
