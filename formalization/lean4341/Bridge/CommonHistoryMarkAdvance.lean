import Bridge.CommonHistoryMarkTrials
import Bridge.CommonHistoryMarkAux
import Bridge.CommonHistoryRealize

/-!
# The matrix target forces the physical local comparison
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1240000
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

/-- Condition on a physical right mark and the current left factor. -/
def advances (ℓ : G →* Multiplicative (ZMod (p.val ^ (k+1)))) (α : ProfileChar p k)
    (v : Nat.Primes) (V : ResidualMatrix p d) (t : Nat.Primes × G) : Prop :=
  ∃ h : orderOf t.2 ∣ t.1.val - 1,
    a.readout (ℓ.comp (Orientation.conductor.factor t.1 t.2 h) / α) v t.1 =
      priorTarget q V r

include hp hb sec A in
theorem advances_of_win (bad : ∀ t, ECPoints.Statement.IsBadPrime E p t → t ∈ base)
    (hv : v ∈ base) (w : Nat.Primes) (u : (ZMod (p.val ^ (n+1)))ˣ)
    (win : (w,u) ∈ W₀) :
    insertMark T hk (w,u) ∈ (L₀).filter (a.advances ℓ α v V) := by
  rw [winning,mem_marks] at win
  obtain ⟨hw,hg,h⟩ := win
  have ht : (w,u) ∈ A₀ := by
    rw [trials,mem_marks]
    exact ⟨hw,hg,h.1⟩
  have hm := (a.mem_trials T hk B z base hp hb rep sec x y w u).mp ht
  refine Finset.mem_filter.mpr ⟨hm,?_⟩
  have hdiv : p.val ^ (n+1) ∣ w.val-1 := (splits_iff
    (show w ≠ p from fun e => (Finset.mem_sdiff.mp hw).2 (e.symm ▸ hp)) (rep u)).mp hg
  let m := chart T hk w u
  have hd := allowed T hdiv m
  let β := actual T hdiv m
  have hβ : Auxiliary E p k B z w β := actual_aux T hk E B base z x y bad hb hm hd
  have ne : v ≠ w := fun e => (Finset.mem_sdiff.mp hw).2 (e ▸ hv)
  have he : β = oriented (Marking.split hk hdiv) (level p k (rep u))⁻¹ := by
    have hh := chart_spec T hk hdiv (rep u)
    rwa [sec] at hh
  obtain ⟨⟨hs,_⟩,hz⟩ := (a.success_iff Ψ Z₀ Y₀ ⟨_,hg⟩).mp h
  refine ⟨hd,?_⟩
  change a.readout (β/α) v w = _
  apply a.oriented_read _ (pair_left hβ ne) _ one_ne_zero
    (a.silent_base (g := ⟨_,hg⟩) hs) hz (τ := rep u) rfl
  rw [pair_right A ne,he]
  simpa only [one_mul,map_one,Units.val_one] using
    orientation_cancel (Marking.split hk hdiv) 1 (rep u)

#print axioms advances_of_win

end Packet
end PairSchedule
end ECPoints.Conductor.HaarFinite
