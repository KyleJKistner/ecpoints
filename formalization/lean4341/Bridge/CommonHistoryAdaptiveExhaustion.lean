import Bridge.CommonHistoryAdaptiveLabel

/-!
# Screening strict prefixes and bounding a single failed search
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
variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (k : ℕ)
    (ℓ : G →* Multiplicative (ZMod (p.val^(k+1)))) (move : ℕ → Prop)

variable (T : PrimeSet) (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (a : ↥(MarkedSpace G X))
local notation "m₀" => markedCoordinates p hp hG a
local notation "x₀" => reduced T (m₀)
local notation "B₀" => retained E p (x₀)




variable (u : TrialSlots m l r ↪ ↥(occupied X (reduced T (markedCoordinates p hp hG a))))
local notation "S₀" => (Union.union (Singleton.singleton p) T : PrimeSet)
local notation "O₀" => tuple E p k ℓ move T hp hG a

open Selmer.Trials
variable {d : ℕ} (L : BaselineLabel E (ℓ.comp a.val.val)) (hr : 0 < r)
    (b₀ : Module.Basis (Fin d) (ZMod p)
      (Higher.tupleSel E p k (decode p k (ℓ.comp a.val.val))))
    (flag : ℕ → PrimeSet → Prop) (w : Target d m)

local notation "D₀" => rowData E p k ℓ T hp hG a u L
local notation "H₀" => rowStream E p k ℓ move T hp hG a u True flag
local notation "P₀" => Adaptive.Data.search (D₀) (H₀) hr b₀ hp w

/-- Every right prime in any exposed prefix divides the conductor of
the actual complete right redraw. No claim about future trials enters
the definition of the current flag. -/
theorem row_uninterrupted (ready : BoxReady X (x₀)) (x : O₀)
    (safe : ∀ R : PrimeSet, (∀ v ∈ R, v.val ∣ kwConductor (ECPoints.Statement.fixedField
      ((redrawEquiv E p k ℓ move T hp hG a ready x).val).val)) → ∀ i, ¬ flag i R) :
    ¬ (P₀).interrupted (w.order*l) r x := by
  rintro ⟨i,_,j,_,_,hn⟩
  apply hn
  exact ⟨safe _ (selected_divides E p k ℓ move T hp hG a ready x
    (rowPast u (j+r*i))) (j+r*i), id⟩

/-- Joint mass of failure and no interruption. This estimate never
conditions the fresh-coordinate law on survival of future tests. -/
theorem row_exhaustion {M : ℕ} (supply : Row.offers (P₀) (w.order*l) r M)
    (pos : 0 < M) :
    prob (fun x => ¬(P₀).found (w.order*l) r x ∧ ¬(P₀).interrupted (w.order*l) r x) ≤
      ((w.order * l : ℕ) : ℝ) * (1 - 1 / (2 * (M:ℝ))) ^ r := by
  have adapt := (D₀).adapted (H₀) hr b₀ hp w (rowKnown E p k ℓ move T hp hG a u True flag)
  have h := (P₀).exhaustion_bound (Row.law _) adapt (Row.lower _ _ _ _ supply) (rate_le_one pos)
  have hsub := (Row.law (O₀)).mono
    (A := fun x => ¬(P₀).found (w.order*l) r x ∧ ¬(P₀).interrupted (w.order*l) r x)
    (B := fun x => (P₀).enter x ∧ ¬(P₀).found (w.order*l) r x ∧
      ¬(P₀).interrupted (w.order*l) r x)
    (fun _ hx => ⟨True.intro,hx⟩)
  have hn := mul_le_of_le_one_right
    (mul_nonneg (Nat.cast_nonneg (w.order*l)) (pow_nonneg (sub_nonneg.mpr (rate_le_one pos)) r))
    ((Row.law (O₀)).mass_le_one (P₀).enter)
  have hc := (Rat.cast_le (K := ℝ)).mpr ((hsub.trans h).trans hn)
  rw [Row.real_mass] at hc
  push_cast at hc ⊢
  exact hc

#print axioms row_uninterrupted
#print axioms row_exhaustion

end Sites
end ECPoints.Exclusion.Pair
