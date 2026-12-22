import Bridge.CommonHistoryAdaptiveFactors

/-!
# Changing only the movable tame factors
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7100

namespace ECPoints.Exclusion.Pair
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Statement
open ECPoints.PowerLocal ECPoints.PowerLocal.Conditioning Tame Filter Topology
open ECPoints.PowerLocal.Box
open OAI.NumberTheory.RankCircuits.XL North
open scoped Classical

variable {G : Type} [CommGroup G] [Fintype G] {I : Type}
  {S : PrimeSet} {X Y : ℝ} {p : Nat.Primes} {n : ℕ}


open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open ECPoints.Global.NorthBridge
open FrobeniusAverage
namespace Sites

open PairSchedule PairSchedule.Adaptive
open ECPoints.Global.RelativeVariety.Residues
open scoped ECPoints.Tate
variable {m l r : ℕ}

namespace PatchingRow
open ECPoints.PowerLocal.Replacement
variable [Fintype I]

variable (T : PrimeSet) (a : Coordinates p n G X)
  (D : Box.Data G ({p} ∪ T) (adjusted T a) I) (c d : D.Config)

theorem inside_forbidden {q : Nat.Primes} (hq : q ∈ ({p} ∪ T : PrimeSet))
    (g : GLoc q) (hg : g ∈ inertia q) : inside D c (North.loc q g) = 1 :=
  inside_off D c q (fun i e => (valid D c i).1 (e ▸ hq)) g hg

/-- A redraw has identical wild and excluded contributions. The tame contributions
from the two choices cancel after cross-multiplication. -/
theorem exchange (hG : IsPGroup p.val G) :
    (redrawn T a (D.build c)).val * inside D d = (redrawn T a (D.build d)).val * inside D c := by
  have lc := ((redrawn T a (D.build c)).property.1).mul (inside_lc D d)
  have ld := ((redrawn T a (D.build d)).property.1).mul (inside_lc D c)
  apply Patching.determined _ _ lc ld
  intro q
  by_cases hq : q = p
  · subst q
    intro i hi
    have h : p ∈ ({p} ∪ T : PrimeSet) := Finset.mem_union_left _ (Finset.mem_singleton_self _)
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply,inside_forbidden T a D d h i hi,
      inside_forbidden T a D c h i hi,redrawn_wild T a (D.build c) i hi,
      redrawn_wild T a (D.build d) i hi]
  apply Tame.same_on_inertia p q hq hG lc ld
  change Tame.read (redrawn T a (D.build c)).val q * Tame.read (inside D d) q =
    Tame.read (redrawn T a (D.build d)).val q * Tame.read (inside D c) q
  by_cases h : q ∈ T
  · have hx (x : D.Config) : Tame.read (inside D x) q = 1 :=
      inside_forbidden T a D x (Finset.mem_union_right _ h) _ (Tame.lift_mem q)
    rw [redrawn_excluded T a (D.build c) h hq, redrawn_excluded T a (D.build d) h hq,
      hx d,hx c]
  have hn : q ∉ ({p} ∪ T : PrimeSet) :=
    fun he => (Finset.mem_union.mp he).elim (fun he => hq (Finset.mem_singleton.mp he)) h
  rw [(redrawn_reads T a (D.build c)).value q hn, (redrawn_reads T a (D.build d)).value q hn,
    read_build D c, read_build D d]
  ac_rfl

end PatchingRow

end Sites
end ECPoints.Exclusion.Pair
