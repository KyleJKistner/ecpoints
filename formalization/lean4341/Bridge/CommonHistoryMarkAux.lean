import Bridge.CommonHistoryMarkSlots
import Bridge.PowerReplacementExists

/-!
# Every compatible mark gives the required local character profile
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.Marking
open Finset
open scoped Classical
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic hiding Frob


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL North Reef
open ECPoints.Curve.Record

open ECPoints.Global.NorthBridge (Frob)
open ECPoints.PowerLocal.Replacement
open ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Curve
open ECPoints.PowerLocal.Box
open scoped Topology

open ECPoints.PowerLocal ECPoints.Conductor
open ECPoints.Global.NorthBridge (Frob)
open ECPoints.Global.NorthBridge
open FrobeniusAverage

variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    {p : Nat.Primes} {k n : ℕ} {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))}
    (T : InertiaType ℓ C n k) (hk : k ≤ n)
    {q : Nat.Primes} (div : p.val ^ (n+1) ∣ q.val - 1)

local notation "N" => p.val ^ (n+1)
local notation "M" => p.val ^ (k+1)

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (B base : Finset Nat.Primes) (z : B → Multiplicative (ZMod (p.val ^ (k+1))))
    (x y : ℝ)

variable {a : G} (hs : ∀ v, ECPoints.Statement.IsBadPrime E p v → v ∈ base)
    (hb : B ⊆ base)
include T hk hs hb in
theorem actual_aux (h : (q,a) ∈ slot E p k ℓ C B z base x y)
    (hd : orderOf a ∣ q.val - 1) :
    Auxiliary E p k B z q (ℓ.comp (Orientation.conductor.factor q a hd)) := by
  obtain ⟨hwin,hC,_,hw,hr⟩ := (mem_slot E B base z x y q a).mp h
  have hout : q ∉ base := (Finset.mem_sdiff.mp hwin).2
  have quiet : Quiet E p q := by
    refine ⟨fun h => hout (hs q (Or.inl h)),?_,?_⟩
    · by_contra hn
      exact hout (hs q (Or.inr hn))
    · have he := (silent_iff E q 1).mpr hw
      simp only [inv_one,one_mul,mul_one] at he
      exact (residual_silent_iff E p _).mp he
  have dq : p.val ^ (n+1) ∣ q.val - 1 := (T.order_eq ⟨a,hC⟩).symm.dvd.trans hd
  obtain ⟨u,hu⟩ := (chart T hk q).surjective ⟨a,hC⟩
  obtain ⟨τ,rfl⟩ := level_onto p n u
  have formula : ℓ.comp (Orientation.conductor.factor q a hd) =
      oriented (split hk dq) (level p k τ)⁻¹ := by
    have he := chart_spec T hk dq τ
    rw [hu] at he
    exact he
  refine ⟨mt (@hb q) hout,quiet,?_,?_,?_,?_⟩
  · rw [formula]
    exact oriented_lc _ _
  · rw [formula]
    exact oriented_away _ _
  · rw [formula]
    exact oriented_full _ _
  · rw [tameReading,dite_eq_left hd] at hr
    exact fun i => congrFun hr i

#print axioms actual_aux

end ECPoints.Conductor.HaarFinite.Marking
