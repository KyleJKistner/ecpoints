import Bridge.CommonHistoryReached
import Bridge.CommonHistoryMarkMargin

/-!
# Success among actual marks at each reached history
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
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

open ECPoints.Exclusion ECPoints.PowerLocal
open Filter NumberField

open ECPoints.Statement
variable {D : ℕ} {W : RationalLaw D} {S : Finset Nat.Primes}
    {hD : 2 ≤ D} {g d₀ : ℕ} {c X : ℝ}

local notation "H" => Intervals.a
local notation "J₀" => Intervals.b

include T hk A in
theorem physical (m : ↥(MarkedSpace G X)) (R : Finset Nat.Primes)
    (hG : IsPGroup p.val G)
    (he : χ = ℓ.comp m.val.val)
    (bad : ∀ v, IsBadPrime E p v → v ∈ S)
    (hB : ∀ v ∈ B, v ∈ S ∨ v.val ∣ kwConductor (ECPoints.Statement.fixedField m.val))
    (hU : ∀ v ∈ U, v ∈ S ∨ v.val ∣ kwConductor (ECPoints.Statement.fixedField m.val) ∨ v ∈ R)
    (ready : IntervalReady W S hD g d₀ c E p X)
    (safe : Pair.clear (W.family S hD) Limits.threshold X (Pair.charge m R))
    (hn : n < g) (hcap : modeCap p n k (Nat.card a.record.Q) ≤ D)
    {i : ℕ} (enough : Tame.Thin.enough X i)
    (small : (B.card:ℝ) ≤ Real.log (Real.log X) ^ 2 + c)
    (hv : v ∈ exposed S m R)
    (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) (shape : Shape j V)
    (hd : Nat.card a.record.Q ≤ d₀) :
    let wins := (slot E p k ℓ C B z (exposed S m R) (H X i) (J₀ X i)).filter
      (a.advances ℓ α v V)
    0 < (wins.card:ℝ) ∧
      ((slot E p k ℓ C B z base (H X i) (J₀ X i)).card:ℝ) ≤
        2*(d₀:ℝ)*(wins.card:ℝ) := by
  have hp : p ∈ S := bad p (Or.inl rfl)
  have mem (v : Nat.Primes) :
      v ∈ exposed S m R ↔ v ∈ S ∨ v.val ∣ Pair.charge m R :=
    mem_exposed m R safe.1 v
  have before : ∀ v ∈ priorSupport E χ ∅ U, v ∈ S ∨ v.val ∣ Pair.charge m R := by
    rw [he]
    exact Pair.earlier p odd hG m ℓ E S R U bad hU
  have labels : B ⊆ exposed S m R := by
    intro v hv
    exact (mem _).mpr ((hB v hv).imp_right (fun h => Pair.covers p odd hG m R v (.inl h)))

  have ht {t : ℝ} (h : Selected.lower X ≤ t) : a.endpoint n B t (W.error t) :=
    a.next_endpoint m R B ℓ hG he bad hB hU ready.screened safe hn hcap h hk
  have e : ((exposed S m R).card:ℝ) ≤ TrialBudget.charge S * Real.log X :=
    TrialBudget.exposed S ready.large _ safe.1 safe.2.1 (fun w hw => (mem w).mp hw)
  obtain ⟨hm,hg⟩ := ready.fits i n k B _ enough hn hk small e
  have ha := TrialBudget.size X i
  have hw := TrialBudget.width X i
  exact a.physical_margin T hk B z base (H X i) (J₀ X i) A V (exposed S m R)
    ((mem p).mpr (.inl hp)) labels (fun w h => (mem w).mpr (.inl (bad w h)))
    (fun w h => (mem w).mpr (before w h)) hv hi wit shape hd hw
    (ht ha) (ht (ha.trans hw)) hm hg

#print axioms physical

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
