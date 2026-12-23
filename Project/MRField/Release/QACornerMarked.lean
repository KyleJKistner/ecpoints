import MRField.Release.QACornerLoci
import MRField.Release.QACornerTests

/-!
# The two distinguished comparisons from character and inertia data

Use a single generator on both sides of the pairing at each mark.
The old prime requires constancy to high precision. The new prime
uses only the singleton evaluated at the chosen generator.
-/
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
local notation "cp" => Cups A η hc ht f killed left right q u X Z site

local notation "Nrm" => Projection.Normal («F» := C) (F' := C') i
  (P₀ site) (P₁ site) (Q₀ site) (P₂ site)
local notation "MarkedAt" => Projection.Distinguished f killed X Z i (P₁ site) (P₂ site)

include dx dy in
theorem distinguished (many : I.Nonempty) (move : VariesAt z I η site z)
    (cups : cp) (norm : Nrm) : MarkedAt := by
  obtain ⟨hx,_⟩ := dx.varying site z (mem_insert_self _ _) move
  obtain ⟨hy,calm⟩ := dy.varying site z (mem_insert_self _ _) move.inverse
  refine ⟨many,?_,cups.high,_,_,hx,hy,
    cups.base,norm⟩
  exact fun g idx hi => calm g idx (mem_insert_of_mem hi) (fun h => C.out (h ▸ hi))

include carry₁ carry₂ qx qy sx sy in
theorem anchor {g : localGal K₀ i} (h : Kummer.Active (r := prime) A i dep θ φ g)
    (hx : C.OldSilent (res g)) (hy : C'.OldSilent (res g)) : Nrm := by
  have l₁ := h.lower (show 1+l ≤ dep from Nat.add_le_add_left (le_max_left _ _) _)
  have l₂ := h.inverse.lower (show 1+t ≤ dep from Nat.add_le_add_left (le_max_right _ _) _)
  exact .anchor g h.inertia
    (Kummer.rotation A θ ht i left (Retwist.carries carry₁ θ ht)
      q qx sx h.good g h.inertia l₁.order l₁.split)
    (Kummer.rotation A θ⁻¹ opp i right (Retwist.carries carry₂ θ⁻¹ opp)
      u qy sy h.good g h.inertia l₂.order l₂.split)
    (Kummer.inertial A φ hc i left q sx h.good h.trivial)
    (Kummer.inertial A φ⁻¹ inv i right u sy h.good h.inverse.trivial) hx hy

open MRChecks.Power MRChecks.Interpolation
include carry₁ carry₂ qx qy sx sy in
theorem fresh {g : localGal K₀ i} (h : Kummer.Active (r := prime) A i dep φ θ g)
    (hx : eval π (C.raw (res g)) {z} ∈ multiples π 2 V)
    (hy : eval π (C'.raw (res g)) {z} ∈ multiples π 2 W) : Nrm := by
  have l₁ := h.lower (show 1+l ≤ dep from Nat.add_le_add_left (le_max_left _ _) _)
  have l₂ := h.inverse.lower (show 1+t ≤ dep from Nat.add_le_add_left (le_max_right _ _) _)
  exact .fresh g h.inertia
    (Kummer.rotation A φ hc i left carry₁ q qx sx h.good g h.inertia l₁.order l₁.split)
    (Kummer.rotation A φ⁻¹ inv i right carry₂ u qy sy h.good g h.inertia l₂.order l₂.split)
    (Kummer.inertial A θ ht i left q sx h.good h.trivial)
    (Kummer.inertial A θ⁻¹ opp i right u sy h.good h.inverse.trivial) hx hy

end QACorner.Sites
#print axioms QACorner.Sites.distinguished
#print axioms QACorner.Sites.anchor
#print axioms QACorner.Sites.fresh
