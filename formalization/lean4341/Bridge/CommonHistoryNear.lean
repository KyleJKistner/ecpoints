import Bridge.CommonHistoryMatched
import Bridge.PowerReplacementExists
import Bridge.PowerReplacementLocal

/-!
# From a candidate to a marked prime via finite Frobenius conditions
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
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


local notation "R" => OldRing p r q
local notation "T" => Subtype (· ∈ earlier r q)
local notation "ζ" => priorSigns q r η
local notation "J" => jointSubgroup E q r η
local notation "σ₀" => priorResidue q r p
open Selmer.Frobenius Selmer.Coprime
open Selmer.SwitchRing.Frame (form)

open ECPoints.PowerLocal.Replacement
open ECPoints.Curve.Record
open Filter
local notation "N" => p.val ^ (k+1)
local notation "Y" => Multiplicative (ZMod (p.val ^ (k+1)))

variable {n : ℕ} {v : Nat.Primes}
    (B : Finset Nat.Primes) (z : B → Multiplicative (ZMod (p.val ^ (k+1)))) (x : ZMod p.val) (V : ResidualMatrix p d)

/-- The exact condition on the prospective oriented Frobenius.
The radical coordinates need not be adjoined to the small recording. -/
def hit (n : ℕ) (g : North.GQ) : Prop :=
  level p n g = 1 ∧ Curve.Silent E p g ∧ a.absolute.value g = a.goal v x 1 V ∧
    ∀ i : B, g (Mode.root p (k+1) i.val) =
      North.zeta (N) ^ (z i).toAdd.val * Mode.root p (k+1) i.val

theorem exists_hit (hi : (Curve.residual E p).IsIrreducible)
    (wit : InertiaWitnesses E η) (hv : Quiet E p v) (sv : p.val ∣ v.val-1)
    (hV : Shape j V) (hk : k ≤ n) :
    ∃ g : North.GQ, a.hit (v := v) B z x V n g := by
  obtain ⟨g,hs,hz,hg⟩ := a.candidate_labels hi wit hv sv x 1 hV (Nat.succ_le_succ hk)
    B (fun i => Kummer.encode (N) (z i))
  refine ⟨g.val,?_,hs,hg,?_⟩
  · have hm : g.val ∈ (cut (level p n)).fixingSubgroup := g.property
    rwa [cut_fixing _ (level_lc p n),MonoidHom.mem_ker] at hm
  · intro i
    have h := Kummer.labels_apply p n (k+1) (Nat.succ_le_succ hk) B g i
    rw [hz] at h
    exact (div_eq_iff (nonzero (Mode.root_pow p (k+1) i.val))).mp h.symm

/-- Auxiliary clauses for the analytic comparison are equality of
the single old observation, the level and the displayed radical values. -/
theorem hit_of_equal {g h : North.GQ} (hg : a.hit (v := v) B z x V n g)
    (ho : a.observation h = a.observation g)
    (hl : level p n h = level p n g)
    (hr : ∀ i : B, h (Mode.root p (k+1) i.val) = g (Mode.root p (k+1) i.val)) :
    a.hit (v := v) B z x V n h := by
  refine ⟨hl.trans hg.1,?_,(a.observed_equal ho).trans hg.2.2.1,
    fun i => (hr i).trans (hg.2.2.2 i)⟩
  rw [residual_silent_iff, (a.captures h g ho).1, ← residual_silent_iff]
  exact hg.2.1

theorem near_hit {g : North.GQ} (hg : a.hit (v := v) B z x V n g) :
    ∀ᶠ h in 𝓝 g, a.hit (v := v) B z x V n h := by
  apply (((IsLocallyConstant.iff_eventually_eq _).mp a.observation_lc g).and
    (((IsLocallyConstant.iff_eventually_eq _).mp (level_lc p n) g).and
      (eventually_all.mpr (fun i : B => North.eventually_eval ℚ g
        (Mode.root p (k+1) i.val))))).mono
  exact fun _ h => a.hit_of_equal B z x V hg h.1 h.2.1 h.2.2

#print axioms hit
#print axioms exists_hit
#print axioms near_hit

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
