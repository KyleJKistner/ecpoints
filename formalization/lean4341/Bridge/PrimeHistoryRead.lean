import Bridge.PrimeHistoryCompare
import Bridge.PrimeHistoryRecord

/-!
# Frobenius readings of the same old cochain for all admissible packets

Only the two selected primes and their two amplitudes vary on the
right-hand side of the reading formula.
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


open Matrix
open scoped Selmer.Pairing
local notation "b₀" => corrected ht V z cyclo

def frobenius (t : Set Nat.Primes) (q : Nat.Primes) :=
  loc point t q (North.frob q)

def difference (p : Nat.Primes) {R W d : Type*}
    [CommRing R] [StarRing R] [Algebra (ZMod p) R]
    [AddCommGroup W] [Module R W] {f : Translation.Form R W}
    (b : Cochain f (GKS (supQ t)) d)
    (q₀ q₁ : Nat.Primes) (a₀ a₁ : (ZMod p)ˣ) :=
  (algebraMap (ZMod p) R a₁.val • b.value (frobenius t q₁) -
    algebraMap (ZMod p) R a₀.val • b.value (frobenius t q₀))ᵀ

omit [Algebra (ZMod p) R] [Finite Γ] in
private theorem pull_value {Δ Λ Ξ : Type*} [Group Δ] [Group Λ] [Group Ξ]
    (b : Cochain f Γ d) (a : Cochain f Δ d) (π : Λ →* Γ) (j : Λ →* Δ)
    {l : Ξ →* Λ} {r : Ξ →* Δ} (eq : j.comp l = r)
    (he : Primitive.inflate b π = Primitive.inflate a j) (g : Ξ) :
    b.value (π (l g)) = a.value (r g) := by
  subst r
  have hv := congrArg (fun c : Cochain f Λ d => c.value (l g)) he
  exact hv

include hs data old_set align in
theorem read_value (q : Nat.Primes) :
    (b₁).value (π (frobenius s q)) = (b₀).value (frobenius t q) :=
  pull_value (b₁) (b₀) π (project i) (project_loc point i q)
    (compatible P eqχ odd hs data i ht old_set z cyclo align) (North.frob q)

include hs data old_set align in
theorem read_target (a : s → (ZMod p)ˣ) :
    Weight.target (P.places point) eqχ odd a =
      difference p (b₀) M.q₀.val M.q₁.val (a M.q₀) (a M.q₁) := by
  let A₀ := quotientSites point M π
  have hv (v : s) : (b₁).value (A₀.σ v) = (b₀).value (frobenius t v.val) :=
    read_value P eqχ odd hs data i ht old_set z cyclo align v.val
  exact congrArg₂ (fun W₁ W₀ : Matrix d d R =>
    (algebraMap (ZMod p) R (a M.q₁).val • W₁ -
     algebraMap (ZMod p) R (a M.q₀).val • W₀)ᵀ) (hv M.q₁) (hv M.q₀)

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.read_value
#print axioms ECPoints.Global.Prime.Excision.History.read_target
