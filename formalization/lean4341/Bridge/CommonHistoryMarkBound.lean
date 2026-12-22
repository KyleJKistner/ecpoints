import Bridge.CommonHistoryMarkAdvance
import Bridge.CommonHistoryReinsert

/-!
# Marking comparison including omitted or repeated primes
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1140000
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

variable {v : Nat.Primes} {α : ProfileChar p k} (A : Auxiliary E p k B z v α)
    (V : ResidualMatrix p d)
local notation "Y₀" => goal a v (-(inertiaValue α v)) 1 V
local notation "W₀" => winning a n B hk Z₀ rep base Y₀ x y

variable (avoid : Finset Nat.Primes) (pa : p ∈ avoid) (ba : B ⊆ avoid)
local notation "Ω₀" => trials a n B hk Z₀ rep avoid x y
local notation "W₁" => winning a n B hk Z₀ rep avoid Y₀ x y
local notation "Ω₁" => slot E p k ℓ C B z avoid x y
local notation "Δ₁" => Finset.filter (advances a ℓ α v V) Ω₁

include T sec pa ba A in
theorem win_bound (bad : ∀ t, ECPoints.Statement.IsBadPrime E p t → t ∈ avoid)
    (hv : v ∈ avoid) :
    (W₁).card ≤ (Δ₁).card := by
  rw [← Finset.card_image_of_injective (W₁) (Marking.insert_inj T hk)]
  apply Finset.card_le_card
  intro t h
  obtain ⟨⟨w,u⟩,hw,rfl⟩ := Finset.mem_image.mp h
  exact a.advances_of_win T hk B z avoid pa ba rep sec x y A V bad hv w u hw

include T in
theorem slot_upper :
    (L₀).card ≤ (Ω₁).card + Nat.totient (p.val ^ (n+1)) * avoid.card := by
  let extra := avoid ×ˢ ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.generators C
  have sub : (L₀) ⊆ (Ω₁) ∪ extra := by
    rintro ⟨w,u⟩ h
    obtain ⟨hw,hC,hr⟩ := (mem_slot E B base z x y w u).mp h
    by_cases hv : w ∈ avoid
    · exact Finset.mem_union_right _ (Finset.mem_product.mpr
        ⟨hv,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hC⟩⟩)
    exact Finset.mem_union_left _ ((mem_slot E B avoid z x y w u).mpr
      ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw).1,hv⟩,hC,hr⟩)
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [show extra.card = _ from Finset.card_product _ _,ECPoints.Curve.Sampling.Moments.Counts.Harmonic.Pivot.generator_count p n T.order T.cyclic,
    mul_comm avoid.card]

include T sec pa ba in
theorem slot_count :
    (L₀).card ≤ (Ω₀).card + Nat.totient (p.val ^ (n+1)) * avoid.card := by
  rw [a.card_trials T hk B z avoid pa ba rep sec x y]
  exact slot_upper T B z base x y avoid

#print axioms slot_count
#print axioms win_bound

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
