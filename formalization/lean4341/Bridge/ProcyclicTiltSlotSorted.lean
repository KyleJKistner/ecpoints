import Bridge.ProcyclicTiltSlotPlacement

/-!
# The projected-order schedule is unchanged by all admissible substitutions
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxErrors 6
set_option maxRecDepth 8500

namespace ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot
open Filter Finset
open scoped Topology Classical



open ECPoints.PowerLocal ECPoints.PowerLocal.Replacement ECPoints.PowerLocal.Box
open ECPoints.Curve.Sampling.Moments.Counts.Tilt.Record
open ECPoints.Conductor ECPoints.Conductor.HaarFinite ECPoints.Conductor.HaarFinite.Tame
open ECPoints.Global.NorthBridge ECPoints.Statement
open OAI.NumberTheory.RankCircuits.XL North
open ECPoints.Curve.Sampling.Moments.Counts.Harmonic
attribute [local instance] isGalois_fixedField
set_option synthInstance.maxHeartbeats 300000


variable {G : Type} [CommGroup G] [Fintype G]
    (p : Nat.Primes) (d : ℕ) (π : G →* Sampling.Cyclic p (d+1))
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (S : PrimeSet)
    (hp : 3 ≤ p.val) (hG : IsPGroup p.val G)
    (hb : ∀ q, IsBadPrime E p q → q ∈ ({p} ∪ S : PrimeSet))
    {X : ℝ}

variable [Fintype ↥(MarkedSpace G X)] (K : Key G p d)
local notation "D₂" => Tilt.Record.block p d π E S hp hG hb (X := X) K
local notation "H₂" => Tilt.Record.panel p d π E S hp hG hb (X := X) K

variable (x : ↥(Tilt.Record.block p d π E S hp hG hb (X := X) K))
local notation "R₃" => Tree.Ordered.schedule (H₂) x
local notation "N₃" => kwConductor (fixedField x.val.val)
local notation "r₃" => reduced S (markedCoordinates p hp hG x.val)
local notation "P₃" => Schedule.place (R₃)
variable (ready : BoxReady X (reduced S (markedCoordinates p hp hG x.val)))
    (b : Assignment p d π E S X K)
local notation "V₀" => Slot.valid p d π E S X K
local notation "W₀" => draw p d π E S hp hG hb K x
local notation "N₄" => kwConductor (IntermediateField.fixedField K.seed.ker)

local notation "a₃" => assignment p d π E S hp hG hb K x
local notation "F₃" => Slot.factor p d π E S X K
local notation "D₀" => ECPoints.PowerLocal.Replacement.Orientation.conductor


local notation "φ₄" => assembled p d π E S K b
local notation "y₄" => redraw p d π E S hp hG hb K x ready b
local notation "L₄" => placement p d π E S hp hG hb K x ready b

theorem ordered {i j : ℕ} {q r : Nat.Primes} (lt : i < j)
    (hq : Box.interval X i q) (hr : Box.interval X j r) : q.val < r.val := by
  have h : Monotone (Intervals.a X) := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (le_add_of_nonneg_right (sq_nonneg _)) hab) (Real.exp_pos _).le
  exact_mod_cast hq.2.trans_lt ((h lt).trans_lt hr.1)

theorem original_tie (i j : Fin K.m) (lt : i < j) (eq : (R₃).degree i = (R₃).degree j) :
    ((P₃) i).val < ((P₃) j).val := by
  obtain ⟨u,hu⟩ := x
  have e : readKey p d π E S hp hG hb u = K := (mem_filter.mp hu).2
  subst K
  exact Tilt.Record.ties p d π E S hp hG hb u lt eq

theorem sort_order : Antitone ((L₄).power (y₄).val d π) := by
  intro i j h
  rw [mark_weight,mark_weight]
  exact (R₃).decreasing h

theorem sort_ties (i j : Fin K.m) (lt : i < j)
    (eq : (L₄).power (y₄).val d π i = (L₄).power (y₄).val d π j) :
    ((L₄).prime i).val < ((L₄).prime j).val := by
  rw [mark_weight,mark_weight] at eq
  have h : K.band i < K.band j := by
    rcases lt_trichotomy (K.band i) (K.band j) with z|z|z
    · exact z
    · exact False.elim (lt.ne (band_injective p d π E S hp hG hb K x ready.simple z))
    · exact False.elim (not_lt_of_ge
        (original_tie p d π E S hp hG hb K x i j lt eq).le
          (ordered z ((W₀).slot j).2 ((W₀).slot i).2))
  exact ordered h (V₀ i (b i)).1 (V₀ j (b j)).1

end ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.ordered
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.original_tie
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.sort_order
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Tilt.Slot.sort_ties
