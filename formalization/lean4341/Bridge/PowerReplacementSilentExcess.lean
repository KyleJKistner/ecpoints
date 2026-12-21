import Bridge.PowerReplacementSilentVariation

/-!
# One-sided comparison on an entire silent stratum

It suffices to prove the small marginal estimate at good marks.
A row on which this fails contains only exceptional marks, so its
entire weight can be charged to the original exception probability.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 130000
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL North Reef Gal
open Matrix Selmer Filter
open scoped MatrixGroups Matrix Classical Topology
namespace ECPoints.PowerLocal.Replacement
open ECPoints.Curve ECPoints.Curve.Record
open ECPoints.Global.NorthBridge
open MarkedData Module NumberField
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d m : ℕ}
open Positions Selmer.Support
open Assignment (Inputs)
open ECPoints.Conductor ECPoints.Conductor.HaarFinite
open ECPoints.Statement
attribute [local instance] isGalois_fixedField
variable {G : Type} [CommGroup G] {ℓ : G →* Sampling.Cyclic p (d+1)}

namespace ConductorBands
variable {J : ConductorBands E m ℓ}
namespace SilentBand
variable (P : J.SilentBand) [Fintype G] {a : ℕ} {Y : ℝ}
  (y : Tame.Coordinates p a G Y) (odd : 3 ≤ p.val)
variable {X : ℝ}

variable (hG : IsPGroup p.val G) (c : (J.model y odd).A.Core)
  (z : (J.model y odd).A.Values (J.model y odd).I c)


open Conditioning

namespace Live

variable {P y odd} (h : P.Live y odd X) (L : ℕ) (ε : ℝ)
  (Good : ↥(MarkedSpace G X) → Prop)
  (small : ∀ x : P.Draw y odd, Good (h.mark x) → P.variation y odd (P.core y odd x) L ≤ ε)

include hG small in
theorem charge_bad :
    (Nat.card {c // ε < P.variation y odd c L} : ℝ) * (P.row y odd X : ℝ) ≤
      prob (fun φ => P.keep y odd X φ ∧ ¬Good φ) := by
  let : Finite ↥(MarkedSpace G X) :=
    (markedSpace_finite (Patching.marked_kw p odd hG) X).to_subtype
  let D := {c // ε < P.variation y odd c L} × (J.lift y odd).Extra × P.Pair
  let f : D → P.Draw y odd :=
    fun x => (P.encode y odd).symm (x.1.val,x.2)
  have ef (x : D) : P.core y odd (f x) = x.1.val :=
    congrArg Prod.fst ((P.encode y odd).apply_symm_apply (x.1.val,x.2))
  let g : D → {φ : ↥(MarkedSpace G X) // P.keep y odd X φ ∧ ¬ Good φ} :=
    fun x => ⟨h.mark (f x),⟨f x,rfl⟩,fun hx =>
      x.1.property.not_ge ((ef x) ▸ small (f x) hx)⟩
  have ig : Function.Injective g := by
    intro x y hxy
    have he : f x = f y := h.mark.injective (congrArg Subtype.val hxy)
    have e : (x.1.val,x.2) = (y.1.val,y.2) := (P.encode _ _).symm.injective he
    exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2
  have hd : (Nat.card D : ℝ) / Nat.card ↥(MarkedSpace G X) ≤
      prob (fun φ => P.keep y odd X φ ∧ ¬Good φ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.card_le_card_of_injective g ig))
      (Nat.cast_nonneg _)
  refine le_trans (le_of_eq ?_) hd
  unfold D row unitAt
  simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Nat.card_eq_fintype_card,
    Fintype.card_prod, Nat.cast_mul]
  ring


include small in
theorem excess_le (unif : (J.model y odd).A.Counting) (he : 0 ≤ ε) :
    (P.excess y odd hG X L : ℝ) ≤
      ε * ((P.weight y odd X * (J.model y odd).weight : ℚ) : ℝ) +
        prob (fun φ => P.keep y odd X φ ∧ ¬Good φ) := by
  have hr : (0:ℝ) ≤ P.row y odd X := by exact_mod_cast (P.row_nonneg y odd (X := X))
  rw [h.excess_formula hG L unif, P.total_formula y odd unif, Rat.cast_mul, Rat.cast_natCast]
  refine le_trans ?_ (add_le_add (le_refl _) (h.charge_bad hG L ε Good small))
  let r := (P.row y odd X : ℝ)
  calc
    _ ≤ ∑ c, (ε * r + (if ε < P.variation y odd c L then (1:ℝ) else 0) * r) := by
      refine Finset.sum_le_sum (fun c _ => ?_)
      rw [← add_mul, mul_comm _ r]
      refine mul_le_mul_of_nonneg_left ?_ hr
      by_cases hc : ε < P.variation y odd c L
      · rw [ite_eq_left hc]
        exact (P.variation_le_one y odd c L).trans (le_add_of_nonneg_left he)
      · rw [ite_eq_right hc,add_zero]
        exact le_of_not_gt hc
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ← Finset.sum_mul,Finset.sum_boole, Nat.card_eq_fintype_card,Fintype.card_subtype]
      unfold r
      ring

end Live

end SilentBand
end ConductorBands
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.charge_bad
#print axioms ECPoints.PowerLocal.Replacement.ConductorBands.SilentBand.Live.excess_le
