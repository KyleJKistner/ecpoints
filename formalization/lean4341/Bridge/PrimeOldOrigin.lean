import Bridge.PrimeOldSources
import Bridge.NorthExcision
import Bridge.PrimeOldDescent
import Bridge.PrimeExcisionTarget

/-!
# Origin of a marked switch and its residual hypotheses

The old symmetric record realized on the support quotient gives the
required origin. Marked inertia is killed by projection. At each old
switch prime and at each mark, the residual Frobenius and inertia
tests follow from the geometric local representation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

open Selmer.ContinuousFibre
open Selmer.ResidualRows
open Selmer.Frobenius

open Selmer.LocalQuotient Selmer.ActionSwitch
open Selmer.KummerAction Selmer.OldPrimes
open ECPoints.Curve ECPoints.Global.NorthBridge
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open scoped ECPoints.Tate

variable (e : Embeddings) {s t : Set Nat.Primes} (M : Marks s) (L : Marks t)
  (i : s ⊆ t) {p : Nat.Primes} (hp : p ∈ s) (odd : 2 < p.val)
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {μ : GKS (supQ s) →* Module.End R V}
  (C : Diagram (sites e M) μ (𝓝) (fun _ => 𝓝))
  [Algebra (ZMod p) R] {χ : GKS (supQ s) →* R}
  (cyclo : ∀ g, χ g = algebraMap (ZMod p) R (character hp g))
  [StarRing R] {f : Translation.Form R V}
  [FiniteDimensional (ZMod p) R] (D : OldContinuous.Data C f χ)
  {ι : Type*} [Fintype ι] (x : OldContinuous.Columns C ι)
  {Q : Type*} [Group Q] (τ : GKS (supQ t) →* Q) (lc : LC₁ (𝓝) τ)

local notation "J" => joint e M i hp odd C cyclo D x τ
local notation "XX" => sources p e L (Recording.π (J)) (Recording.onto (J)) (joint_lc e M i hp odd C cyclo D x τ lc)

abbrev origin : Sources.Origin (XX) (J).descend C χ :=
  Sources.Origin.of_record D x (old_injective e M hp odd C cyclo)
    (half_spec (R := R) odd) (project i) (J) (XX) rfl

theorem lost (h₀ : L.q₀.val ∉ s) (h₁ : L.q₁.val ∉ s) :
    (origin e M L i hp odd C cyclo D x τ lc).Lost := by
  intro v hv j hj
  suffices v ∉ Set.range (old i) from kill e i v this j hj
  have h : v.val ∉ s := by
    rcases hv with rfl | rfl
    · exact h₀
    · exact h₁
  rintro ⟨w,rfl⟩
  exact h w.property

section Reduction
variable [StarRing (ZMod p)] {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
  {f₀ : Translation.Form (ZMod p) W} {q : V →+ W}
  {ν : GKS (supQ s) →* Module.End (ZMod p) W}
  (red : Chart.Transition q f χ f₀ (character hp) μ ν)
  (ker : ∀ v, q v = 0 → v ∈ RingHom.ker red.ρ • (⊤ : Submodule R V))

def jet : JetReduction (J).descend (XX).π f₀ (ν.comp (project i)) where
  ρ := { red.ρ with commutes' z := split_residue red.ρ z }
  p := q
  surj := red.onto
  kernel := ker
  act g := red.act (project i g)
  pair := red.pair

end Reduction

section Residue

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] [StarRing (ZMod p)]
  {Γ : Type} [Group Γ] {π₀ : GKS (supQ t) →* Γ}
  (onto : Surjective π₀) (hc : LC₁ (𝓝) π₀)
  {f₀ : Translation.Form (ZMod p) (Leaf p)}
  {ν : GKS (supQ t) →* Module.End (ZMod p) (Leaf p)}
  {c : Cochain f Γ ι} (red : JetReduction c π₀ f₀ ν)
  (atPrime : ∀ q : Nat.Primes, ν.comp (loc point t q) = localRep E p q)
  (prior : Finset t)
  (quiet : ∀ v : t, relevant (quotientSites point L π₀) prior v → Quiet E p v.val)

def residue_tests : Sources.Origin.Residue (X := sources p point L π₀ onto hc) red prior where
  fr v := (localRep E p v.val (North.frob v.val)).toAddMonoidHom
  action v _ w := (red.act (loc point t v.val (North.frob v.val)) w).trans
    (LinearMap.congr_fun (DFunLike.congr_fun (atPrime v.val) _) _)
  silent v h := (quiet v h).fixed
  inert := by
    intro v a ha w
    obtain ⟨j,hj,rfl⟩ := ha
    have eq := DFunLike.congr_fun (atPrime v.val.val) j
    have hq := quiet v.val (Or.inl v.property)
    exact (red.act (loc point t v.val.val j) w).trans
      (LinearMap.congr_fun (eq.trans (quiet_unramified E p hq _ hj)) _)

end Residue

end ECPoints.Global.Prime.Excision

#print axioms ECPoints.Global.Prime.Excision.origin
#print axioms ECPoints.Global.Prime.Excision.lost
#print axioms ECPoints.Global.Prime.Excision.jet
#print axioms ECPoints.Global.Prime.Excision.residue_tests
