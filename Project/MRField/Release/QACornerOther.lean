import MRField.Release.QACornerLoci

/-! # Inertia at the two marks and opposite old slopes -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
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

local notation "calm" => Projection.Split i C L₀ ∧ Projection.Split i C' H
local notation "λ₀" => residue p a

include carry₁ carry₂ dx dy in
theorem split_mark (ok : Good.sound A p prime) (change : VariesAt z I η site z) : calm := by
  have lx := (dx.varying site z (mem_insert_self _ _) change).2
  have ly := (dy.varying site z (mem_insert_self _ _) change.inverse).2
  exact ⟨Kummer.outside_split A φ hc i left carry₁ ok
      (fun g _ idx hi => lx g idx (mem_insert_of_mem hi) (fun h => C.out (h ▸ hi))),
    Kummer.outside_split A φ⁻¹ inv i right carry₂ ok
      (fun g _ idx hi => ly g idx (mem_insert_of_mem hi) (fun h => C.out (h ▸ hi)))⟩

include dx dy in
theorem opposite_old (g : G) (idx : ι) (hi : idx ∈ I) :
    C'.digit λ₀ g idx = -C.digit λ₀ g idx := by
  apply opposite_coordinates (dx.edges g idx (mem_insert_of_mem hi)) (dy.edges g idx (mem_insert_of_mem hi))
  change (_ / _) * ((η ∅ g)⁻¹ / (η {idx} g)⁻¹) = 1
  rw [div_mul_div_comm,mul_inv_cancel,mul_inv_cancel,div_one]

end QACorner.Sites
#print axioms QACorner.Sites.split_mark
#print axioms QACorner.Sites.opposite_old
