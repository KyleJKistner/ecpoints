import Bridge.CommonHistoryBareMargin

/-!
# A positive fraction of actual marked primes passes the whole prefix test
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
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


open ECPoints.Curve.Record Marking FrobeniusAverage
open ECPoints.PowerLocal.Replacement
open ECPoints.Statement
variable {G : Type} [CommGroup G] [Fintype G] {C : Subgroup G}
    {n : ℕ} (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1))))
    (T : InertiaType ℓ C n k) (hk : k ≤ n)
    (B : Finset Nat.Primes) (z : B → Multiplicative (ZMod (p.val ^ (k+1))))
    (v : Nat.Primes) (α : ProfileChar p k) (V : ResidualMatrix p d)

local notation "P₀" => PairSchedule.Prior E χ q r U η b odd
local notation "G₀" => serves E χ q r U η b odd ℓ B z v α V
open ECPoints.Exclusion ECPoints.PowerLocal
open Filter NumberField

open ECPoints.Statement
variable {D : ℕ} {W : RationalLaw D} {S : Finset Nat.Primes}
    {hD : 2 ≤ D} {g d₀ : ℕ} {c X : ℝ}

local notation "H" => Intervals.a
local notation "J₀" => Intervals.b


open Packet (IntervalReady exposed)
variable (A : Auxiliary E p k B z v α)

include T hk A in
theorem all_slots (m : ↥(MarkedSpace G X)) (R : Finset Nat.Primes)
    (hG : IsPGroup p.val G)
    (he : χ = ℓ.comp m.val.val)
    (bad : ∀ v, IsBadPrime E p v → v ∈ S)
    (hB : ∀ v ∈ B, v ∈ S ∨ v.val ∣ kwConductor (ECPoints.Statement.fixedField m.val))
    (hU : ∀ v ∈ U, v ∈ S ∨ v.val ∣ kwConductor (ECPoints.Statement.fixedField m.val) ∨ v ∈ R)
    (ready : IntervalReady W S hD g d₀ c E p X)
    (safe : Pair.clear (W.family S hD) Limits.threshold X (Pair.charge m R))
    (hn : n < g) (hcap : fieldCap p g d₀ ≤ D)
    (base : Finset Nat.Primes) (sub : base ⊆ exposed S m R)
    {i : ℕ} (enough : Tame.Thin.enough X i)
    (small : (B.card:ℝ) ≤ Real.log (Real.log X) ^ 2 + c)
    (hv : v ∈ exposed S m R)
    (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) (shape : Shape j V)
    {dmax : ℕ} (hd : d ≤ dmax) (hsize : recordCap p j l dmax ≤ d₀) :
    let wins := (slot E p k ℓ C B z (exposed S m R) (H X i) (J₀ X i)).filter
      G₀
    wins ⊆ slot E p k ℓ C B z base (H X i) (J₀ X i) ∧
      0 < (wins.card:ℝ) ∧
      ((slot E p k ℓ C B z base (H X i) (J₀ X i)).card:ℝ) ≤
        2*(d₀:ℝ)*(wins.card:ℝ) := by


  by_cases prior : Nonempty (P₀)
  · exact slot_margin E χ q r U η b odd ℓ T hk B z v α V A m R hG he bad hB hU ready safe hn hcap
      base sub enough small hv hi wit shape prior hd hsize
  have mem (w : Nat.Primes) :
      w ∈ exposed S m R ↔ w ∈ S ∨ w.val ∣ Pair.charge m R :=
    Packet.mem_exposed m R safe.1 w
  have labels : B ⊆ exposed S m R := by
    intro w hw
    exact (mem _).mpr ((hB w hw).imp_right (fun h => Pair.covers p odd hG m R w (.inl h)))
  have old (w : Nat.Primes) (h : IsBadPrime E p w) : w ∈ exposed S m R :=
    (mem w).mpr (.inl (bad w h))
  have cap := (Bare.linear_cap E p n odd hi j l dmax).trans hsize
  have mass := Bare.physical E p n k B hk z odd hi T base bad ready safe hn hcap cap
    (exposed S m R) (fun w hw => (mem _).mpr (.inl hw)) labels
    (fun w hw => (mem _).mp hw) enough small
  constructor
  · rintro ⟨w,u⟩ h
    have hh := (mem_slot E B _ z _ _ w u).mp (Finset.mem_filter.mp h).1
    obtain ⟨hw,rest⟩ := hh
    obtain ⟨intv,off⟩ := Finset.mem_sdiff.mp hw
    exact (mem_slot E B base z _ _ w u).mpr
      ⟨Finset.mem_sdiff.mpr ⟨intv,mt (@sub w) off⟩,rest⟩
  · have heq : (slot E p k ℓ C B z (exposed S m R) (H X i) (J₀ X i)).filter G₀ =
        slot E p k ℓ C B z (exposed S m R) (H X i) (J₀ X i) := by
      apply Finset.filter_true_of_mem
      intro t ht
      exact (serves_iff E χ q r U η b odd ℓ T hk B z v α V A _ old labels hv _ _ ht).mpr
        (fun h => (prior h).elim)
    rw [heq]
    exact mass

#print axioms all_slots

end PairSchedule
end ECPoints.Conductor.HaarFinite
