import Bridge.PrimeMarkedInertia

/-!
# Orders in the finite recording field

Use the normalized integer order in the number-field completion.
Its absolute norm agrees with the chosen local embedding. The
divisibility required on the decomposition-fixed field follows
directly from the absolute unramified norm theorem.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5500
namespace ECPoints.Global.Prime.Excision.Marked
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


open ECPoints.Global.NorthBridge Selmer.KummerAction
open Selmer.CochainLift Selmer.ActionSwitch
variable {Γ F : Type} [Field F] [Group Γ]
  {π : GKS (supQ s) →* Γ} {D : Roots (ZMod p) F} {L : Γ →* (F →+* F)}

open NumberField
namespace FieldModel
variable {q : Nat.Primes}

section Orders
variable (K : IntermediateField ℚ ℂ) [NumberField K] (i : qbar →+* Qpbar q)
local notation "w" => finPlace K i

def order (x : K) : ℤ :=
  if h : x ≠ 0 then (w).ord ((Place.fin (w)).algebraUnits (Units.mk0 x h)) else 0

theorem norm_eq {x : K} (hx : x ≠ 0) :
    ‖i (inclAlg K x)‖ = (w).step ^ (-order K i x) := by
  rw [order,dite_eq_left hx,← FinPlace.norm_eq,Place.coe_algebraUnits,
    Place.norm_algebraMap,Place.abv_fin,abv_finPlace]
  rfl

theorem order_eq {x : K} (hx : x ≠ 0) (n : ℤ) :
    order K i x = n ↔ ‖i (inclAlg K x)‖ = (w).step ^ (-n) := by
  rw [order,dite_eq_left hx,FinPlace.ord_eq_iff,Place.coe_algebraUnits,
    Place.norm_algebraMap,Place.abv_fin,abv_finPlace]
  rfl

theorem order_unit {x : K} (hx : x ≠ 0) :
    order K i x = 0 ↔ ‖i (inclAlg K x)‖ = 1 := by
  rw [order_eq K i hx,neg_zero,zpow_zero]

theorem order_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    order K i (x/y) = order K i x - order K i y := by
  have h : (w).step ≠ 0 := (zero_lt_one.trans (w).one_lt_step).ne'
  rw [order_eq K i (div_ne_zero hx hy),map_div₀,map_div₀,norm_div,norm_eq K i hx,norm_eq K i hy,
    ← zpow_sub₀ h,neg_sub_neg,neg_sub]

theorem order_prime : order K i (q.val : K) ≠ 0 := by
  intro hz
  have h := (order_unit K i (Nat.cast_ne_zero.mpr q.property.ne_zero)).mp hz
  rw [map_natCast,map_natCast] at h
  exact (North.norm_p_lt_one q).ne h

theorem order_multiple {x : K} (hx : x ≠ 0)
    (fix : ∀ g ∈ North.inertia q, g (i (inclAlg K x)) = i (inclAlg K x)) :
    order K i (q.val : K) ∣ order K i x := by
  obtain ⟨n,hn⟩ := North.unram_zpow (p := q)
    ((map_ne_zero i).mpr ((map_ne_zero (inclAlg K)).mpr hx)) fix
  have he := norm_eq K i (Nat.cast_ne_zero.mpr q.property.ne_zero)
  rw [map_natCast,map_natCast] at he
  refine ⟨n,(order_eq K i hx _).mpr ?_⟩
  erw [hn,he,← zpow_mul,neg_mul]

end Orders

namespace Model
variable (B : Model π) (mu : ∀ g : GQ, π (Detection.pi s g) = 1 →
  g (tateRoot p.val) = tateRoot p.val)
  (e : Embeddings) (M : Marks s) (lπ : LC₁ (𝓝) π)
local notation "A" => quotientSites e M π
local notation "Y" => realization B mu

def localValue (v : s) (split : p.val ∣ v.val.val - 1) :
    KummerAction.LocalValue ((Y).site e M lπ v split) where
  ord := order B.K (e v.val)
  q_ne := Nat.cast_ne_zero.mpr v.val.property.ne_zero
  nonzero := order_prime _ _
  div _ _ := order_div _ _
  unit x hx := by
    erw [order_unit B.K (e v.val) hx,← North.small_ne_zero v.val]
    constructor
    · intro h
      exact ⟨⟨x,((North.small_ne_zero v.val).mp h).le⟩,rfl,h⟩
    · rintro ⟨u,rfl,h⟩
      exact h
  base x hx fixed := by
    apply order_multiple _ _ hx
    intro a _
    have he := fixed (decompositionMap e π v a)
    exact ((Y).local_action e v a x).symm.trans (congrArg ((Y).embedding e v) he)

end Model
end FieldModel
end ECPoints.Global.Prime.Excision.Marked

#print axioms ECPoints.Global.Prime.Excision.Marked.FieldModel.Model.localValue
