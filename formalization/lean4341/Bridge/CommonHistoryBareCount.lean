import Bridge.CommonHistoryBare

/-!
# Bare slot cardinalities and a positive density for all frozen labels
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
set_option maxErrors 8

namespace ECPoints.Conductor.HaarFinite.PairSchedule.Bare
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
open Marking Packet ECPoints.Statement
open ECPoints.Curve.Sampling
open ECPoints.PowerLocal.Replacement
open Module IntermediateField

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
    (n k : ℕ) (B : Finset Nat.Primes) (hk : k ≤ n)
    (z : B → Multiplicative (ZMod (p.val ^ (k+1))))
    (odd : 3 ≤ p.val) (hi : (Curve.residual E p).IsIrreducible)

local notation "Ψ" => Kummer.labels p n (k+1) (Nat.succ_le_succ hk) B
local notation "M₀" => Kummer.linearField E p n
local notation "Z₀" => freeze (p := p) (k := k) B z
local notation "L₀" => MonoidHom.rangeRestrict (special E p n)
local notation "V₀" => MonoidHom.prod (L₀) Ψ
local notation "π₀" => MonoidHom.rangeRestrict (V₀)

local notation "test₀" => Bare.event E p n k B hk z
variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    {ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))} (T : InertiaType ℓ C n k)
    (base : Finset Nat.Primes) (hp : p ∈ base) (hb : B ⊆ base)
    (rep : (ZMod (p.val ^ (n+1)))ˣ → North.GQ)
    (sec : ∀ u, Record.level p n (rep u) = u) (x y : ℝ)
local notation "A₀" => marks (window x y base) Frob (BaseGal p n) rep (π₀) test₀
local notation "Ω₀" => slot E p k ℓ C B z base x y
include hp hb sec in
theorem mem_trials (w : Nat.Primes) (u : (ZMod (p.val ^ (n+1)))ˣ) :
    (w,u) ∈ A₀ ↔ insertMark T hk (w,u) ∈ Ω₀ := by
  rw [mem_marks,insertMark,mem_slot]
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
    obtain ⟨hs,hz⟩ := (event_iff E p n k B hk z ⟨_,h⟩).mp H
    exact ⟨f.property,allowed T ((splits_iff hne t).mp h) f,
      (silent_iff E w t).mp hs,(hr h).mp hz⟩
  · rintro ⟨_,hd,hs,hz⟩
    have h : t⁻¹ * Frob w * t ∈ BaseGal p n :=
      (splits_iff hne t).mpr ((T.order_eq f).symm.dvd.trans hd)
    exact ⟨h,(event_iff E p n k B hk z ⟨_,h⟩).mpr ⟨(silent_iff E w t).mpr hs,(hr h).mpr hz⟩⟩

include hp hb sec in
theorem image_trials :
    (A₀).image (insertMark T hk) = Ω₀ := by
  ext t
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨w,u⟩,h,rfl⟩
    exact (mem_trials E p n k B hk z T base hp hb rep sec x y w u).mp h
  · intro ht
    have h : Subgroup.zpowers t.2 = C := (Finset.mem_filter.mp ht).2.1
    obtain ⟨u,hu⟩ := exists_insert T hk h
    exact ⟨(t.1,u),(mem_trials E p n k B hk z T base hp hb rep sec x y _ _).mpr
      (hu.symm ▸ ht),hu⟩

include T hp hb sec in
theorem card_trials :
    (A₀).card = (Ω₀).card := by
  rw [← image_trials E p n k B hk z T base hp hb rep sec x y,
    Finset.card_image_of_injective _ (insert_inj T hk)]



include odd hi in
theorem lower {d₀ : ℕ} (hd : Nat.card (LinearImage E p n) ≤ d₀) :
    1 ≤ (d₀ : ℝ)*((p.val:ℝ)^(k+1))^B.card*portionOf (test₀) := by
  obtain ⟨g,hg,hs⟩ := silent_labels E p n odd hi (k+1) (Nat.succ_le_succ hk) B Z₀
  have hpos : 0 < Nat.card {t // test₀ t} := by
    apply Nat.card_pos_iff.mpr
    exact ⟨⟨⟨(π₀) g,(event_iff E p n k B hk z g).mpr ⟨hs,hg⟩⟩⟩,inferInstance⟩
  have hcount : Nat.card (V₀).range ≤ d₀ * (p.val^(k+1))^B.card := by
    have h : Nat.card (V₀).range ≤ Nat.card (LinearImage E p n) *
        Nat.card (Kummer.Labels B (p.val^(k+1))) := by
      rw [← Nat.card_prod]
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    rw [Kummer.labels_card,Nat.card_eq_fintype_card (α := ↥B),Fintype.card_coe] at h
    exact h.trans (Nat.mul_le_mul_right _ hd)
  have hp : 0 < (Nat.card (V₀).range:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [portionOf,← mul_div_assoc,le_div_iff₀ hp,one_mul]
  exact_mod_cast hcount.trans (Nat.le_mul_of_pos_right _ hpos)

#print axioms card_trials
#print axioms lower

end ECPoints.Conductor.HaarFinite.PairSchedule.Bare
