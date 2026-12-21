import Bridge.PrimeHistoryTable

/-!
# Corrected cochains under inflation to larger supports
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 210000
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

variable {R W d : Type*} [CommRing R] [StarRing R] [Algebra (ZMod p) R]
  [AddCommGroup W] [Module R W] {f : Translation.Form R W}
  (hp : p ∈ s) (U : Finset s) (c : Cochain f (GKS (supQ s)) d)
  (cyclo : ∀ g, c.χ g = algebraMap (ZMod p) R (character hp g))

local notation "G" => GKS (supQ s)

open Selmer.Primitive

section Equality
variable {Γ : Type*} [Group Γ]

omit [Algebra (ZMod p) R] in
theorem ext_cochain {x y : Cochain f Γ d}
    (L : x.L = y.L) (χ : x.χ = y.χ) (z : x.x = y.x) (b : x.b = y.b) : x = y := by
  cases x
  cases y
  cases L
  cases χ
  cases z
  cases b
  rfl

end Equality

variable (i : s ⊆ t) {V : Finset t} (old_set : U.map (old i) = V)
local notation "c₁" => Primitive.inflate c (project i)

omit [Algebra (ZMod p) R] in
private theorem coefficient_up {Γ Δ Λ : Type*} [Group Γ] [Group Δ] [Group Λ]
    (z : Cochain f Γ d) (π : Λ →* Γ) {l : Δ →* Γ} {r : Δ →* Λ}
    (eq : π.comp r = l) (g h : Δ) :
    (Primitive.inflate z π).Z (r g) ((Primitive.inflate z π).primitive (r h)) =
      z.Z (l g) (z.primitive (l h)) := by
  subst l
  rfl

omit [Algebra (ZMod p) R] in
theorem coefficient_project (p : Nat.Primes) (q : s) :
    coefficient (c₁) p (old i q) = coefficient c p q :=
  coefficient_up c (project i) (project_loc point i q.val) (probe p q.val) (North.frob q.val)

theorem adjustment_sum (g : G) : adjustment hp U c g =
    ∑ q ∈ U, algebraMap (ZMod p) R (κ hp q g) • coefficient c p q :=
  Finset.sum_attach U (fun q => algebraMap (ZMod p) R (κ hp q g) • coefficient c p q)

include old_set in
theorem adjustment_project (g : GKS (supQ t)) :
    adjustment (i hp) V (c₁) g = adjustment hp U c (project i g) := by
  rw [adjustment_sum,adjustment_sum,← old_set,Finset.sum_map]
  exact Finset.sum_congr rfl fun q _ => by rw [coefficient_project,κ_project]

include cyclo in
theorem cyclo_project (g : GKS (supQ t)) :
    (c₁).χ g = algebraMap (ZMod p) R (character (i hp) g) :=
  (cyclo (project i g)).trans (congrArg (algebraMap _ R)
    (DFunLike.congr_fun (project_char i hp) g))

include old_set in
theorem corrected_project :
    corrected (i hp) V (c₁) (cyclo_project hp c cyclo i) =
      Primitive.inflate (corrected hp U c cyclo) (project i) := by
  apply ext_cochain
  · rfl
  · rfl
  · rfl
  funext g
  exact congrArg (c.b (project i g) - ·) (adjustment_project hp U c i old_set g)

end ECPoints.Global.Prime.Excision.History
#print axioms ECPoints.Global.Prime.Excision.History.adjustment_project
#print axioms ECPoints.Global.Prime.Excision.History.corrected_project
