import Bridge.PrimeHistorySymmetry

/-!
# Symmetry and silence from arithmetic packets

The primitive and local scalar tests in any one enlarged packet suffice.
Both conclusions concern the cochain on the old support itself.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.History
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.Transcendence.Modularity.Def (factInterp)
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Module Procyclic
open Selmer Primitive Boundary ScalarRealization
open Arithmetic (Bottom supQ)
open Filter Topology
open scoped Classical
attribute [local instance] factInterp
variable {s t : Set Nat.Primes} {p : Nat.Primes}

open Selmer.Bar Selmer.Frobenius
open ECPoints.Global.NorthBridge
open ECPoints.Global.Prime.Excision.Marked Marked.FieldModel

open Selmer.KummerAction Selmer.OldPrimes
variable (hp : p ∈ s) {Γ : Type} [Group Γ] {π : GKS (supQ s) →* Γ}
  {M : Marks s} {U : Finset s} (P : Packet π p M U)
  {R W d : Type*} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  {c : Cochain f Γ d} (eqχ : c.χ = P.roots.cyclo P.model.action (algebraMap (ZMod p) R))
variable [Finite Γ]
local notation "A" => quotientSites point M π
local notation "K" => KummerAction.Family.kummer
  (KummerAction.Places.family (Packet.places P point)) (algebraMap (ZMod p) R) eqχ
local notation "u" => fun v => Cochain.primitive c (Sites.σ (A) v)

variable (odd : (2 : ZMod p) ≠ 0)
  (hs : c.Symmetric) (data : OldData (quotientSites point M π) U c
    (fun v => c.primitive ((quotientSites point M π).σ v)))

local notation "b₁" => Weight.normalized (Packet.places P point) eqχ odd

variable {V : Finset t} (i : t ⊆ s) (ht : p ∈ t)
  (old_set : V.map (old i) = U)
  (z : Cochain f (GKS (supQ t)) d)
  (cyclo : ∀ g, z.χ g = algebraMap (ZMod p) R (character ht g))
  (align : Primitive.inflate c π = Primitive.inflate z (project i))


open DualNumber TrivSqZeroExt Selmer.ProjectiveTables
open scoped Selmer.Pairing
local notation "b₀" => corrected ht V z cyclo

include hs data old_set align eqχ odd in
theorem symmetric_of_packet :
    (b₀).Symmetric := by
  let y := (JetRing.half (ZMod p) R).fst
  have hy : y+y = 1 := congrArg (fun a : R[ε] => a.fst) (JetRing.half_spec R odd)
  have sa : (b₁).Symmetric := ((K).simultaneous c (u) hy data).2.2.2.1
  have sb : (Primitive.inflate (b₁) π).Symmetric := fun g => sa (π g)
  rw [compatible P eqχ odd hs data i ht old_set z cyclo align] at sb
  intro g
  obtain ⟨g,rfl⟩ :=
    (Arithmetic.projection_quotient (Arithmetic.includePlaces i)).surjective g
  exact sb g

omit [Algebra (ZMod p) R] [Finite Γ] in
private theorem pull_silent {Δ Λ Ξ : Type*} [Group Δ] [Group Λ] [Group Ξ]
    (b : Cochain f Γ d) (a : Cochain f Δ d) (π : Λ →* Γ) (j : Λ →* Δ)
    {l : Ξ →* Λ} {r : Ξ →* Δ} (eq : j.comp l = r)
    (he : Primitive.inflate b π = Primitive.inflate a j) (g : Ξ)
    (h : b.Silent (π (l g))) : a.Silent (r g) := by
  subst r
  have hx : (Primitive.inflate b π).Silent (l g) := h
  rw [he] at hx
  exact hx

omit [Finite Γ] in
include align in
theorem silent_of_packet (q : Nat.Primes) (h : c.Silent (π (frobenius s q))) :
    (b₀).Silent (frobenius t q) :=
  pull_silent c z π (project i) (project_loc point i q) align (North.frob q) h

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.symmetric_of_packet
#print axioms ECPoints.Global.Prime.Excision.History.silent_of_packet
