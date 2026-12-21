import Bridge.ProcyclicAbsoluteClasses
import Bridge.SignedRetained
import Bridge.SignedOmitted
import Selmer.AllPlacesDual

/-!
# The signed family computes quotients of the actual primary Selmer dual

The retained-site conditions and the omitted-inertia conditions agree
with the geometric tests at every finite prime. The identification is
linear for the intrinsic cyclotomic action. The induced equivalence on
contragredient character quotients holds for every additive target.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 250000

namespace ECPoints.Global.NorthBridge.Signed
open OAI.NumberTheory.Transcendence Arith
open ECPoints.Global.Arithmetic (supQ)
open Selmer KummerPreimage Primitive Matrix
open Selmer.SwitchRing Selmer.SwitchRing.Frame Selmer.SwitchRing.Frame.Arithmetic
open Function Filter Topology Boundary ContinuousFibre Normalize
open ECPoints.PadicChart
open OAI.NumberTheory.RankCircuits.XL
open KummerPreimage.Tower

open FibreSubgroup AllPlaces Duality

section Retained
variable {s : Set Nat.Primes} (M : Prime.Marks s)
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (H : GKS (supQ s) →* Module.End R V) (v : s)

local notation "T₀" => NorthBridge.retained M
local notation "L₀" => MonoidHom.comp H (Prime.loc NorthBridge.point s v.val)

theorem retained_at (U : Submodule R (H1 (L₀) (𝓝))) (z : cycles (H.comp (π s)) (𝓝)) :
    (T₀).restrict H v ((boundaries (H.comp (π s)) (𝓝)).mkQ z) ∈
        U.map ((T₀).localInflate H v) ↔
      (boundaries (L₀) (𝓝)).mkQ (atPrimeCycle v.val H z) ∈ U := by
  have h : (T₀).localInflate H v ((boundaries (L₀) (𝓝)).mkQ (atPrimeCycle v.val H z)) =
      (T₀).restrict H v ((boundaries (H.comp (π s)) (𝓝)).mkQ z) := rfl
  constructor
  · rintro ⟨w,hw,he⟩
    exact ((T₀).local_injective H v (he.trans h.symm)) ▸ hw
  · exact fun hx => ⟨_,hx,h⟩

end Retained

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) {s : Set Nat.Primes}
  (hp : p ∈ s) (good : ∀ q ∉ s, Ramification.Good E q)
  {J : Type} [CommRing J] [StarRing J] (C : Cyclo.Data J (ZMod p) p.val)
  (complete : Complete C.π) (χ : Additive (GKS (supQ s)) →+ Fin p.val)
  (lc : LC₁ (𝓝) (fun g => χ (.ofMul g)))

local notation "D₀" => tateData E p hp good
local notation "P" => unramifiedPoints E s
local notation "D" => data E p hp good C complete χ lc
local notation "u" => frame E p hp good C complete χ lc
local notation "A₀" => matrix E p hp good C complete χ
local notation "ρ₀" => act E p hp good C complete χ lc
variable (M : Prime.Marks s) (quiet : Set s)

variable [StarRing (ZMod p)] [TrivialStar (ZMod p)]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  (ψ : ι → Additive (GKS (supQ s)) →+ Fin p.val)
  (lcψ : ∀ i, LC₁ (𝓝) (fun g => ψ i (.ofMul g)))
  (fixed : ∀ v ∉ quiet, ∀ g, ν ψ ((Prime.sites NorthBridge.point M).loc v g) = 1)
  {m : ℕ} (hm : 0 < m)
  (hquiet : ∀ v ∈ quiet, Quiet E p v.val) (e : ι → Fin p.val) (odd : 2 < p.val)

local notation "H₀" => switched E p hp good C complete χ lc ψ e m
local notation "H₁" => MonoidHom.comp (H₀) (π s)
local notation "M₀" => absoluteModule E p C
local notation "η₀" => total χ ψ e
local notation "ξ₀" => pullCharacter p (η₀)
local notation "H₂" => absoluteRep E p C (ξ₀)
local notation "B₀" => siteBaseline E p hp good C complete χ lc M quiet ψ lcψ fixed hm hquiet
local notation "R₀" => NorthBridge.retained M
local notation "U₀" => Baseline.places (B₀) (character C.root e)
local notation "S₀" => Retained.subgroup (R₀) (H₀) (discarded s) (U₀)
local notation "S₁" => absoluteSelWith E p C (ξ₀)
local notation "h₀" => absoluteClasses E p hp good C complete χ lc ψ e m


include odd in
theorem selmer_iff (y : H1 (H₁) (𝓝)) :
    letI := M₀
    y ∈ (S₀) ↔ (h₀) y ∈ (S₁) := by
  let := M₀
  obtain ⟨z,rfl⟩ := (boundaries (H₁) (𝓝)).mkQ_surjective y
  refine ((R₀).mem_subgroup (H₀) (discarded s) (U₀) _).trans ?_
  refine Iff.trans ?_ (geometric_tests E p hp good C complete χ lc ψ e m z).symm
  have hr (v : s) :=
    (retained_at M (H₀) v ((U₀) v) z).trans
      (retained_mem E p hp good C complete χ lc M quiet ψ lcψ fixed hm hquiet e v odd
        (atPrimeCycle v.val (H₀) z))
  have ho (q : Nat.Primes) (hq : q ∉ s) :=
    omitted_mem E p hp good C complete χ lc ψ lcψ e m q hq z
  constructor
  · rintro ⟨a,b⟩ q
    by_cases h : q ∈ s
    · exact (hr ⟨q,h⟩).mp (a ⟨q,h⟩)
    · exact (ho q h).mp (b ⟨q,h⟩)
  · exact fun h => ⟨fun v => (hr v).mpr (h v.val),fun q => (ho q.val q.property).mpr (h q.val)⟩

noncomputable def selmerEquiv :
    letI := M₀
    (S₀) ≃ₗ[J] (S₁) :=
  letI := M₀
  (h₀).ofSubmodules _ _ (LinearClasses.map_eq (h₀)
    (selmer_iff E p hp good C complete χ lc M quiet ψ lcψ fixed hm hquiet e odd))

noncomputable def dualEquiv (U : Type*) [AddCommGroup U] (r : J) :
    letI := M₀
    ModScalar (StarDual (S₀) U) r ≃ₗ[J] ModScalar (StarDual (S₁) U) r :=
  letI := M₀
  AllPlaces.charactersMod
    (selmerEquiv E p hp good C complete χ lc M quiet ψ lcψ fixed hm hquiet e odd) U r

end ECPoints.Global.NorthBridge.Signed

#print axioms ECPoints.Global.NorthBridge.Signed.retained_at
#print axioms ECPoints.Global.NorthBridge.Signed.selmer_iff
#print axioms ECPoints.Global.NorthBridge.Signed.selmerEquiv
#print axioms ECPoints.Global.NorthBridge.Signed.dualEquiv
