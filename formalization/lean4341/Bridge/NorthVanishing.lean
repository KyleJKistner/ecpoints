import Bridge.NorthQuiet

/-!
# Unique primitives at silent primes

The dimension calculation uses geometric Kummer classes and the local
Euler formula. The inverse Frobenius difference gives the unique
primitive for every locally constant cocycle, with no extra hypothesis
on its restriction to inertia.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Gal Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate

open Selmer Primitive Bar Boundary ContinuousFibre ResidualRows
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (odd : 3 ≤ p.val) {q : Nat.Primes} (h : Quiet E p q)
local notation "r" => localRep E p q
local notation "V" => Leaf p
local notation "k" => ZMod p

include h

theorem quiet_bijective :
    Bijective (fun x : V => (r) (North.frob q) x - x) := by
  apply Finite.injective_iff_bijective.mp
  exact (injective_iff_map_eq_zero ((r) (North.frob q) - 1 : Module.End k (V))).mpr
    (fun x hx => h.fixed x (sub_eq_zero.mp hx))

def quietInverse : V ≃ₗ[k] V :=
  (LinearEquiv.ofBijective ((r) (North.frob q) - 1) (quiet_bijective E p h)).symm

theorem quiet_unramified (i : North.GLoc q) (hi : i ∈ North.inertia q) : (r) i = 1 :=
  Record.residual_unram E p q h.away h.good hi

include odd

theorem quiet_classes : Subsingleton (classesAt E p q) := by
  let _ := finite_at E p q
  apply (Module.finrank_zero_iff (R := k)).mp
  rw [kummer_half E p q odd,quiet_zero E p h,finrank_bot,mul_zero]

theorem quiet_h1 : Subsingleton (FibreSubgroup.H1 (r) (𝓝)) := by
  let _ := quiet_classes E p odd h
  exact (ECPoints.Local.Unramified.archiveEquiv (r)).symm.injective.subsingleton

theorem quiet_primitive (z : North.GLoc q → V) (lc : LC₁ (𝓝) z) (dz : d1 (r) z = 0) :
    ∃! x : V, d0 (r) x = z := by
  let _ := quiet_h1 E p odd h
  obtain ⟨x,hx⟩ := (FibreSubgroup.class_zero
    (⟨z,lc,dz⟩ : FibreSubgroup.cycles (r) (𝓝))).mp (Subsingleton.elim _ _)
  exact ⟨x,hx,fun y hy => (quiet_bijective E p h).injective (congrFun (hy.trans hx.symm) _)⟩

theorem quiet_formula (z : North.GLoc q → V) (lc : LC₁ (𝓝) z) (dz : d1 (r) z = 0) :
    d0 (r) (quietInverse E p h (z (North.frob q))) = z := by
  obtain ⟨x,rfl,_⟩ := quiet_primitive E p odd h z lc dz
  exact congrArg (d0 (r)) ((LinearEquiv.ofBijective ((r) (North.frob q) - 1)
    (quiet_bijective E p h)).symm_apply_apply x)

variable {s : Set Nat.Primes} (hs : Allowed E p s)
local notation "L" => MonoidHom.comp (action E p hs) (Prime.loc point s q)

theorem quiet_loc_h1 : Subsingleton (FibreSubgroup.H1 (L) (𝓝)) := by
  rw [action_prime]
  exact quiet_h1 E p odd h

theorem quiet_loc_primitive (z : North.GLoc q → V) (lc : LC₁ (𝓝) z) (dz : d1 (L) z = 0) :
    ∃! x : V, d0 (L) x = z := by
  rw [action_prime] at dz ⊢
  exact quiet_primitive E p odd h z lc dz

end ECPoints.Global.NorthBridge
#print axioms ECPoints.Global.NorthBridge.quiet_formula
#print axioms ECPoints.Global.NorthBridge.quiet_loc_primitive
