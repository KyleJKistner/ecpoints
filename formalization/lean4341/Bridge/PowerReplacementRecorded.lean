import Bridge.PowerReplacementLog

/-!
# Conditional frequency on the revealed record

A supplied interval tag can already determine the entire local record.
In that case `known_of_log` permits the test on precisely that tag.
Alternatively, append the revealed record explicitly. The frequency
test in `recorded_tail` is then required on this finer partition.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 6200
set_option synthInstance.maxHeartbeats 110000
open OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (d : ℕ)
local notation "M" => p.val ^ (d+1)
local notation "C" => Multiplicative (ZMod (M))
local notation "k" => ZMod p
variable (m : ℕ)
variable {Ω Γ : Type} [Fintype Ω]

namespace Experiment
variable {E p d m} (P : Experiment E p d m Ω Γ)

omit [Fintype Ω] in
theorem known_of_log
    (logs : ∀ (i : Fin m) (ω x : Ω), P.tag i.val x = P.tag i.val ω →
        (P.draw x).log i.val = (P.draw ω).log i.val) : P.Known :=
  fun i ω x h => Draw.known i.isLt.le (logs i ω x h)

abbrev WithLog (p : Nat.Primes) (d m : ℕ) (Γ : Type) :=
  Γ × (Table p d × (Fin m → Option (Table p d)))

def recorded : Experiment E p d m Ω (WithLog p d m Γ) where
  draw := P.draw
  μ := P.μ
  nonneg := P.nonneg
  tag i ω := (P.tag i ω, (P.draw ω).log i)
  alive := P.alive

omit [Fintype Ω] in
theorem recorded_known : P.recorded.Known :=
  P.recorded.known_of_log fun _ _ _ h => congrArg Prod.snd h

theorem recorded_tags (i : Fin m) (ω x : Ω) :
    x ∈ P.recorded.fibre i ω ↔
      P.tag i.val x = P.tag i.val ω ∧ (P.draw x).log i.val = (P.draw ω).log i.val := by
  simp only [fibre,Finset.mem_filter,Finset.mem_univ,true_and,recorded,Prod.mk.injEq]

theorem recorded_tail (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
    {t : ℕ} {u δ : ℚ} (w : Window u δ (c₃ E p) t m) (small : 1580*δ ≤ 337*u)
    (survived : ∀ i : Fin m, ∀ ω, P.alive (i.val+1) ω → P.alive i.val ω)
    (adapted : ∀ i : Fin m, ∀ ω x, P.recorded.tag i.val x = P.recorded.tag i.val ω →
      P.alive i.val ω → P.alive i.val x)
    (law : ∀ i : Fin m, ∀ ω, (P.draw ω).A.hits.card ≤ t → P.alive (i.val+1) ω →
      P.recorded.Frequency i ω) (n : ℕ) :
    P.upper n ≤ P.discarded (fun ω => (P.draw ω).A.hits.card ≤ t) +
      (13/2) * P.weight / 2^n := by
  have h := P.recorded.check_on (fun ω => (P.draw ω).A.hits.card ≤ t) P.recorded_known
    (fun i ω _ h x hx => adapted i ω x hx (survived i ω h)) law
  exact h.window odd hi w small n

end Experiment
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.Experiment.recorded_known
#print axioms ECPoints.PowerLocal.Replacement.Experiment.recorded_tail
