import Bridge.CommonHistoryMarkSlots
import Bridge.CommonHistoryWindowCost

/-!
# The marked denominator is exactly the physical trial cell
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 8700
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite

open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits.XL Reef North
open ECPoints.Global.Arithmetic (supQ)
open ECPoints.Global ECPoints.Global.NorthBridge ECPoints.Curve
open Selmer Selmer.Primitive Selmer.SwitchRing ReadRing DualNumber TrivSqZeroExt ResidualRows Matrix
open scoped Classical Fin.CommRing ECPoints.Tate


open ECPoints.Global.Prime.Excision
open Selmer.SwitchRing.Frame (Two)
open ECPoints.Global.RelativeVariety Residues ECPoints.PrimePowerSwitch
open Selmer.SwitchRing.Frame.Arithmetic
open CommonHistory
open scoped Topology

namespace PairSchedule

attribute [local instance] arrayStar ReadRing.finite ReadRing.module_finite

variable {p : Nat.Primes} {k j l d : ℕ} {I : Type}
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (χ : ProfileChar p k)
    (place : Fin j × Fin l ↪ I) (q : Fin j × Fin l) (r : Fin j × Fin l → ℕ)
    (U : Finset Nat.Primes) (η : ↥(earlier r q) → ProfileChar p k)
    (b : Module.Basis (Fin d) (ZMod p) (Higher.tupleSel E p k (decode p k χ)))
    (odd : 2 < p.val)


namespace Packet

variable {E χ place q r U η b odd} (a : Packet E χ place q r U η b odd)


open ECPoints.Curve.Record Marking FrobeniusAverage
open ECPoints.PowerLocal.Replacement
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic (tameReading)
variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    {n : ℕ} {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))}
    (T : InertiaType ℓ C n k) (hk : k ≤ n)
    (B : Finset Nat.Primes) (z : B → Multiplicative (ZMod (p.val ^ (k+1))))
    (base : Finset Nat.Primes) (hp : p ∈ base) (hb : B ⊆ base)
    (rep : (ZMod (p.val ^ (n+1)))ˣ → North.GQ)
    (sec : ∀ u, level p n (rep u) = u)
    (x y : ℝ)
local notation "Ψ" => Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B
local notation "Z₀" => freeze (p := p) (k := k) B z
local notation "A₀" => trials a n B hk Z₀ rep base x y
local notation "L₀" => slot E p k ℓ C B z base x y

include hp hb sec in
theorem mem_trials (w : Nat.Primes) (u : (ZMod (p.val ^ (n+1)))ˣ) :
    (w,u) ∈ A₀ ↔ insertMark T hk (w,u) ∈ L₀ := by
  rw [trials,mem_marks,insertMark,mem_slot]
  refine and_congr_right fun hw => ?_
  have haway := (Finset.mem_sdiff.mp hw).2
  have hne : w ≠ p := fun h => haway (h.symm ▸ hp)
  have hout : w ∉ B := mt (@hb w) haway
  let t := rep u
  have ht : level p n t = u := sec u
  let f := chart T hk w u
  have he : f = chart T hk w (level p n t) := by rw [ht]
  have hr : ∀ h : t⁻¹ * Frob w * t ∈ BaseGal p n,
      (Ψ ⟨_,h⟩ = Z₀ ↔ tameReading p k ℓ B (w,f.val) = z) := by
    intro h
    rw [he]
    exact (tame_iff T hk ((splits_iff hne t).mp h) B hout t ⟨_,h⟩ rfl z).symm
  constructor
  · rintro ⟨h,H⟩
    obtain ⟨hs,hz⟩ := (a.condition_iff Ψ Z₀ ⟨_,h⟩).mp H
    exact ⟨f.property,allowed T ((splits_iff hne t).mp h) f,
      (silent_iff E w t).mp hs,(hr h).mp hz⟩
  · rintro ⟨_,hd,hs,hz⟩
    have h : t⁻¹ * Frob w * t ∈ BaseGal p n :=
      (splits_iff hne t).mpr ((T.order_eq f).symm.dvd.trans hd)
    exact ⟨h,(a.condition_iff Ψ Z₀ ⟨_,h⟩).mpr ⟨(silent_iff E w t).mpr hs,(hr h).mpr hz⟩⟩

include hp hb sec in
theorem image_trials :
    (A₀).image (insertMark T hk) = L₀ := by
  ext t
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨w,u⟩,h,rfl⟩
    exact (a.mem_trials T hk B z base hp hb rep sec x y w u).mp h
  · intro ht
    have h : Subgroup.zpowers t.2 = C := (Finset.mem_filter.mp ht).2.1
    obtain ⟨u,hu⟩ := exists_insert T hk h
    exact ⟨(t.1,u),(a.mem_trials T hk B z base hp hb rep sec x y _ _).mpr
      (hu.symm ▸ ht),hu⟩

include T hp hb sec in
theorem card_trials :
    (A₀).card = (L₀).card := by
  rw [← a.image_trials T hk B z base hp hb rep sec x y,
    Finset.card_image_of_injective _ (insert_inj T hk)]

#print axioms card_trials

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
