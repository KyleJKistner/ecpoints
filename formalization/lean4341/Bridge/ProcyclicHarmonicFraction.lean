import Bridge.ProcyclicHarmonicProjection

/-!
# Rational prime density with the exact cyclotomic denominator
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3600

namespace ECPoints.Curve.Sampling.Moments.Counts.Harmonic
open Filter Finset
open scoped Topology Classical


open OAI.NumberTheory.BSD.RADCOM OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.RankCircuits.XL.North
open ECPoints.Curve ECPoints.Curve.Record OAI.NumberTheory.RankCircuits.XL
open ECPoints.Global.NorthBridge MarkedData
open Reef
open ECPoints.Curve.Record.Kummer

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) (n : ℕ)
local notation "J" => MonoidHom.range (Curve.joint E p (level p n))
local notation "Lin" => LinearImage E p n
local notation "Tag" => (ZMod (p.val ^ (n+1)))ˣ
local notation "H" => MonoidHom.ker (projection E p n)

def eventEquiv (d : ℕ) :
    {g : (J) // splitWidth E p n d g} ≃ {h : (H) // checkWidth E p n d h.val} where
  toFun g := ⟨⟨g.val,MonoidHom.mem_ker.mpr g.property.2⟩,g.property.1⟩
  invFun h := ⟨h.val.val,h.property,MonoidHom.mem_ker.mp h.val.property⟩

theorem event_card (d : ℕ) :
    Nat.card {g : (J) // splitWidth E p n d g} =
      Nat.card {x : (Lin) // Gamma.dim p x.val = d} := by
  have he := Equiv.subtypeEquiv (p := fun x : (Lin) => Gamma.dim p x.val = d)
    (q := fun h : (H) => checkWidth E p n d h.val)
    (baseEquiv E p n) (fun x => (base_width E p n x d).symm)
  rw [Nat.card_congr (eventEquiv E p n d),Nat.card_congr he]

theorem joint_card :
    Nat.card (J) = Nat.card (Lin) * Nat.totient (p.val^(n+1)) := by
  rw [← (H).card_mul_index,Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr (projection_onto E p n),
    Subgroup.card_top,← Nat.card_congr (baseEquiv E p n),
    Nat.card_eq_fintype_card (α := (Tag)),ZMod.card_units_eq_totient]


theorem frequency (d : ℕ) :
    portionOf (splitWidth E p n d) =
      (Gamma.frac p E n d : ℝ) / Nat.totient (p.val^(n+1)) := by
  rw [portionOf,event_card,joint_card,Gamma.frac]
  push_cast
  rw [div_div]

theorem width_density (d : ℕ) :
    LogDensity (charge (fun q => MarkedData.width E p q = d ∧ p.val^(n+1) ∣ q.val-1))
      ((Gamma.frac p E n d : ℝ) / Nat.totient (p.val^(n+1))) := by
  rw [← frequency]
  refine (quotient (Curve.joint E p (level p n))
    (joint_lc E p _ (level_lc p n)) _ (stable_width E p n d)).congr ?_
  filter_upwards [eventually_cofinite_ne p] with q hq
  simp only [charge,width_at E p n q d hq]
  split <;> simp_all only

end ECPoints.Curve.Sampling.Moments.Counts.Harmonic

#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.event_card
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.joint_card
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.frequency
#print axioms ECPoints.Curve.Sampling.Moments.Counts.Harmonic.width_density
