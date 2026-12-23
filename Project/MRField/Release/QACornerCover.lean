import MRField.Release.QACornerCalmSites

/-! # The local region of a panel

The support, the characters and the two chosen generators are shared
by the two working lattices. Only proper-vertex inertia tests enter.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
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

include carry₁ carry₂ qx qy sx sy dx dy in
theorem region (layout : loc)
    (cups : ∀ v, Kummer.Keep S o e v → Cups A η hc ht f killed left right q u X Z v)
    (tx : OffTest A η C) (ty : OffTest A η⁻¹ C')
    (hx : C.OldSilent G₀) (hy : C'.OldSilent G₀)
    (nx : eval π (C.raw G₁) {z} ∈ multiples π 2 V)
    (ny : eval π (C'.raw G₁) {z} ∈ multiples π 2 W) :
    X.Region f killed Z S o e C₁ C₂ := by
  have hx' (v) (mem : Kummer.Keep S o e v) :=
    Kummer.retained A φ hc S o e v left q mem
  have hy' (v) (mem : Kummer.Keep S o e v) :=
    Kummer.retained A φ⁻¹ inv S o e v right u mem
  refine ⟨layout.out₀,layout.out₁,?_,?_,?_,?_,?_⟩
  · have mem : Kummer.Keep S o e o := .inr (.inl rfl)
    rw [hx' o mem,hy' o mem]
    exact distinguished A η hc ht f killed left right q u X Z dx dy (prime := o.1) o.2
      layout.many layout.anchor (cups o mem)
      (anchor A η hc ht left right carry₁ carry₂ q u qx qy sx sy
        (prime := o.1) o.2 layout.old_prime hx hy)
  · have mem : Kummer.Keep S o e e := .inr (.inr rfl)
    rw [hx' e mem,hy' e mem]
    exact distinguished A η hc ht f killed left right q u X Z dx dy (prime := e.1) e.2
      layout.many layout.fresh (cups e mem)
      (fresh A η hc ht left right carry₁ carry₂ q u qx qy sx sy
        (prime := e.1) e.2 layout.new_prime nx ny)
  · intro v
    have mem : Kummer.Keep S o e (standard v.val) := .inl (by rw [Point.standard_place]; exact v.prop)
    rw [hx' _ mem,hy' _ mem]
    rcases layout.retained v with same | ⟨idx,idxI,move⟩
    · exact stationary A η hc ht f killed left right q u X Z dx dy (prime := v.val.resPrime)
        (pointAt v.val) layout.many same (cups _ mem)
    exact varying A η hc ht f killed left right carry₁ carry₂ q u X Z qx qy sx sy dx dy
      (prime := v.val.resPrime) (pointAt v.val) idx idxI move (cups _ mem)
  · intro v hv vo ve
    obtain ⟨ok,_,off⟩ := layout.outside v hv vo ve
    have out := omitted_site hv vo ve
    exact ⟨dx.offsite tx sx ok off out,dy.offsite ty sy ok off.inverse out,
      fun g hg => dx.quiet off g hg z (mem_insert_self _ _)⟩
  · exact split_all A η hc ht left right carry₁ carry₂ q u dx dy S o e layout

end QACorner.Sites
#print axioms QACorner.Sites.region
