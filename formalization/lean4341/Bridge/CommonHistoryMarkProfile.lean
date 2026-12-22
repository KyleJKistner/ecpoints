import Bridge.CommonHistoryMarking

/-!
# Each orientation recovers the full projected local character
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.Marking
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record

open ECPoints.Global.NorthBridge (Frob)
open ECPoints.PowerLocal.Replacement
open ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Curve
open ECPoints.PowerLocal.Box
open scoped Topology

variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    {p : Nat.Primes} {k n : ℕ} {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))}
    (T : InertiaType ℓ C n k) (hk : k ≤ n)
    {q : Nat.Primes} (div : p.val ^ (n+1) ∣ q.val - 1)

local notation "N" => p.val ^ (n+1)
local notation "M" => p.val ^ (k+1)

omit [Fintype G] in
include T div in
theorem allowed (a : Generator C) : orderOf a.val ∣ q.val - 1 :=
  (T.order_eq a).dvd.trans div

include hk div in
theorem split : (M) ∣ q.val - 1 :=
  (pow_dvd_pow p.val (Nat.succ_le_succ hk)).trans div

def actual (T : InertiaType ℓ C n k) (div : p.val ^ (n+1) ∣ q.val - 1)
    (a : Generator C) := ℓ.comp (Orientation.conductor.factor q a.val (allowed T div a))

include T hk div in
theorem normalized :
    ∃ a : Generator C, actual T div a = character (split hk div) := by
  obtain ⟨i,_,hi⟩ := North.cycl₁_onto_inertia q (Orientation.conductor.gen q)
  have ho := Pivot.generating_value p k Orientation.conductor (split hk div) hi
  obtain ⟨x,hx⟩ := T.onto_direction ⟨_,ho⟩
  change ℓ x.val = character (split hk div) (North.loc q i) at hx
  let a : Generator C := ⟨x.val,T.generates x.property (hx ▸ ho)⟩
  refine ⟨a,?_⟩
  ext g
  obtain ⟨m,hm⟩ := Orientation.conductor.spans q (cycl₁ q g)
  change ℓ (Orientation.conductor.direct q x.val (allowed T div a) (cycl₁ q g)) =
    character (split hk div) g
  rw [← hm,map_zpow,Orientation.direct_apply,map_zpow,hx,← map_zpow]
  apply agrees
  rw [map_zpow,hi]
  exact hm

theorem mark_actual (a : Generator C) (u : (ZMod (N))ˣ) :
    actual T div (identify T a u) = actual T div a ^ u⁻¹.val.val := by
  let b := identify T a u
  have he := Orientation.conductor.direct_eq q b.val (allowed T div b)
    ((Orientation.conductor.direct q a.val (allowed T div a)) ^ u⁻¹.val.val) (by
      rw [MonoidHom.pow_apply,Orientation.direct_apply]; rfl)
  ext g
  change ℓ (Orientation.conductor.direct q b.val (allowed T div b) (cycl₁ q g)) =
    (actual T div a ^ u⁻¹.val.val) g
  rw [he,MonoidHom.pow_apply,map_pow,MonoidHom.pow_apply]
  rfl

include T hk div in
/-- The correspondence is at the full inertia level, even if the
chosen character has lower order. No count of lifts is omitted. -/
theorem exists_chart :
    ∃ f : (ZMod (N))ˣ ≃ Generator C, ∀ τ : GQ,
      actual T div (f (level p n τ)) =
        oriented (split hk div) (level p k τ)⁻¹ := by
  obtain ⟨a,ha⟩ := normalized T hk div
  refine ⟨identify T a,?_⟩
  intro τ
  rw [mark_actual,ha]
  ext g
  apply Multiplicative.toAdd.injective
  rw [MonoidHom.pow_apply,toAdd_pow,oriented_value,nsmul_eq_mul,
    ← map_inv,compatible hk,map_inv]

#print axioms exists_chart

end ECPoints.Conductor.HaarFinite.Marking
