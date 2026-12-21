import Bridge.PrimeExcisionDiagram
import Bridge.NorthBasis
import Selmer.MixedModelData
import Selmer.RowsJet

/-!
# Excision at quiet primes of the elliptic residual action

The Frobenius difference is invertible after reduction at each
quiet site. Lift surjectivity over any nilpotent coefficient ideal,
then use finiteness. Neither a zero value of the new direction nor
triviality of the scalar character at Frobenius is required.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 6500
namespace ECPoints.Global.Prime.Excision
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ includePlaces projection projection_quotient projection_tate)
open Detection (pi)
open Filter Topology
attribute [local instance] factInterp

open Selmer.ExcisionTrace
open scoped Classical

attribute [local instance] Site.grp Site.top Site.cont Site.sep
open Selmer.ContinuousFibre
open ECPoints.Curve ECPoints.Global.NorthBridge Selmer.ResidualRows
open Selmer.Frobenius DualNumber TrivSqZeroExt
open scoped Selmer.Pairing ECPoints.Tate

open Selmer.ProjectiveTables

section Lift
variable {R X Y : Type*} [CommRing R] [AddCommGroup X] [Module R X] [Finite X]
  [AddCommGroup Y]

theorem lift_bijective {I : Ideal R} {n : ℕ} (nil : I ^ n = ⊥)
    (π : X →+ Y) (sur : Surjective π) (ker : ∀ x, π x = 0 → x ∈ I • (⊤ : Submodule R X))
    (A : Module.End R X) (B : Y → Y) (res : ∀ x, π (A x) = B (π x))
    (onto : Surjective (fun y => B y - y)) :
    Bijective ((A - LinearMap.id) : Module.End R X) := by
  apply Finite.surjective_iff_bijective.mp
  apply LinearMap.range_eq_top.mp
  apply Translation.nilpotent_lift _ nil
  apply top_unique
  intro x _
  obtain ⟨y,hy⟩ := onto (π x)
  obtain ⟨u,rfl⟩ := sur y
  let T : Module.End R X := A - LinearMap.id
  refine Submodule.mem_sup.mpr ⟨T u,⟨u,rfl⟩,x - T u,ker _ ?_,by abel⟩
  change π (x - (A u - u)) = 0
  rw [map_sub,map_sub,res,sub_eq_zero]
  exact hy.symm

end Lift

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  {s t : Set Nat.Primes} (i : s ⊆ t) (quiet : ∀ q ∈ t, q ∉ s → Quiet E p q)
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Finite V]

include quiet in
theorem invert_residual (hs : Allowed E p s) :
    Invert point s t (action E p hs) := by
  intro q hq hn
  change Bijective ((((action E p hs).comp (loc point s q)) (North.frob q) - LinearMap.id) :
    Module.End (ZMod p) (Leaf p))
  rw [action_prime]
  exact quiet_bijective E p (quiet q hq hn)

include quiet in
theorem invert_lift {I : Ideal R} {n : ℕ} (nil : I ^ n = ⊥)
    (μ : GKS (supQ s) →* Module.End R V) (π : V →+ Leaf p)
    (sur : Surjective π) (ker : ∀ x, π x = 0 → x ∈ I • (⊤ : Submodule R V))
    (act : ∀ q ∈ t, q ∉ s → ∀ x, π (μ (loc point s q (North.frob q)) x) =
      localRep E p q (North.frob q) (π x)) :
    Invert point s t μ :=
  fun q hq hn => lift_bijective nil π sur ker _ _ (act q hq hn)
    (quiet_bijective E p (quiet q hq hn)).surjective

section Model

variable [StarRing R] [StarRing (ZMod p)] [Finite R]
  (M : Marks s) (L : Marks t) {μ : GKS (supQ s) →* Module.End R V}
  {ν : GKS (supQ t) →* Module.End (ZMod p) (Leaf p)}
  {ξ : GKS (supQ t) →* R} {χ : GKS (supQ t) →* ZMod p}
  {f : Translation.Form R V} {f₀ : Translation.Form (ZMod p) (Leaf p)} {pr : V →+ Leaf p}
  {F : Diagram (sites point L) (μ.comp (project i)) (𝓝) (fun _ => 𝓝)}
  {G : Diagram (sites point L) ν (𝓝) (fun _ => 𝓝)}
  {red : Chart.Transition pr f ξ f₀ χ (μ.comp (project i)) ν}
  {charts : Chart.Family pr (RingHom.ker red.ρ) f ξ f₀ χ F G}
  (D : MixedModel.Data red charts)
  (atPrime : ∀ q : Nat.Primes, ν.comp (loc point t q) = localRep E p q)

include quiet D atPrime in
theorem invert_model : Invert point s t μ := by
  obtain ⟨n,hn⟩ := D.nil
  apply invert_lift E p quiet hn _ pr red.onto D.kernel
  intro q _ _ x
  have h := red.act (loc point t q (North.frob q)) x
  have hq := DFunLike.congr_fun (atPrime q) (North.frob q)
  exact h.trans (LinearMap.congr_fun hq (pr x))

def added_model (K : Diagram (sites point M) μ (𝓝) (fun _ => 𝓝)) :
    (retain M t).Added (intermediate point M K t) K :=
  added point M K (invert_model E p i quiet L D atPrime)

end Model


section Jet
variable {Γ d : Type*} [Group Γ] [StarRing R] [Finite R] [StarRing (ZMod p)]
  [Algebra (ZMod p) R]
  {f : Translation.Form R V} {f₀ : Translation.Form (ZMod p) (Leaf p)}
  {c : Cochain f Γ d} {φ : GKS (supQ s) →* Γ}
  {ν : GKS (supQ s) →* Module.End (ZMod p) (Leaf p)}
  (atPrime : ∀ q : Nat.Primes, ν.comp (loc point s q) = localRep E p q)
  (red : JetReduction c φ f₀ ν) (units : ∀ a, red.ρ a ≠ 0 → IsUnit a)
  (dir : Direction Γ R)

attribute [local instance] JetRing.finite

include quiet atPrime units in
theorem invert_jet : Invert point s t ((Jet.L c dir).comp φ) := by
  let := JetRing.maximal_alg red.ρ
  let : Finite (Jet.V R V) := Finite.of_injective
    (fun x : Jet.V R V => (Jet.fst x, Jet.snd x))
    (fun _ _ h => Jet.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  let m := JetRing.m red.ρ.toRingHom
  have nil : m ^ (Nat.card R + 1) = ⊥ := JetRing.nilpotent_of_units (ρ := red.ρ.toRingHom) units
  apply invert_lift E p quiet nil _ red.jet red.onto (red.jet_kernel nil)
  intro q _ _ x
  have h := red.action dir (loc point s q (North.frob q)) x
  have hq := DFunLike.congr_fun (atPrime q) (North.frob q)
  exact h.trans (LinearMap.congr_fun hq (red.jet x))

def added_jet (M : Marks s)
    (K : Diagram (sites point M) ((Jet.L c dir).comp φ) (𝓝) (fun _ => 𝓝)) :
    (retain M t).Added (intermediate point M K t) K :=
  added point M K (invert_jet E p quiet atPrime red units dir)

end Jet

end ECPoints.Global.Prime.Excision
#print axioms ECPoints.Global.Prime.Excision.added_model
#print axioms ECPoints.Global.Prime.Excision.added_jet
