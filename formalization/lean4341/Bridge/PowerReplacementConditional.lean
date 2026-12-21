import Bridge.PowerReplacementPattern

/-!
# Conditional rank bound for raw cyclic rows

The event may condition on the entire set of winning positions.
No independence from their prime values is imposed on the old
Selmer classes. The exceptional event is tested on the corresponding
prime marginal alone. Empty strata are permitted in the inequality.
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

namespace ArrayData
variable (A : ArrayData E p d m) (D : Orientation)

theorem rate_proj {Ω U V : Type} [Fintype Ω] [Fintype U] [Fintype V] [Nonempty Ω]
    (e : Ω ≃ U × V) (P : U → Prop) :
    rate (fun x => P (e x).1) = rate P := by
  let ev : {x : Ω // P (e x).1} ≃ {u : U // P u} × V :=
    (e.subtypeEquiv (q := fun y => P y.1) (fun _ => Iff.rfl)).trans
      Equiv.prodSubtypeFstEquivSubtypeProd
  have hv : Nonempty V := ⟨(e (Classical.arbitrary Ω)).2⟩
  have hn : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold rate
  rw [Fintype.card_congr ev,Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,
    Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ hn

variable (s : Finset (Fin m))

theorem given_mask [Nonempty (A.On s)] (P : Row (A.pick s).X → Prop) :
    rate (fun x : A.On s => P (A.chosen s x)) = rate P :=
  rate_proj (A.disintegrate s) P

theorem rank_law [Nonempty (A.On s)] (P : ℕ → Prop) :
    rate (fun x : A.On s => P (A.rawRank D x.val)) =
      rate (fun y => P ((A.pick s).rank D y)) := by
  simp only [A.rank_on D s]
  exact A.given_mask s (fun y => P ((A.pick s).rank D y))

theorem rate_nonneg {Ω : Type} [Fintype Ω] (P : Ω → Prop) : 0 ≤ rate P := by
  unfold rate
  positivity

variable (unif : A.Counting)
  {U : Type*} {good : ℕ → Prop} (F : BadFields U good) (T : ℕ)
  (odd : 3 ≤ p.val) (hi : (residual E p).IsIrreducible)
  (S : Finset Nat.Primes) (covers : ∀ q, bad E p q → q ∈ S)
  (detect : ∀ i ∈ s, Split.Detects E p (A.panel i).n S (A.panel i).band F T)

include unif odd hi covers detect in
theorem tail_on {u δ : ℚ} (window : Window u δ (c₃ E p) (s.card + A.base.hits.card) s.card)
    (small : 1580*δ ≤ 337*u) (r : ℕ) :
    rate (fun x : A.On s => r ≤ A.rawRank D x.val) ≤
      rate (F.exceptional (A.pick s).prior T) + (13/2) / 2^r := by
  cases isEmpty_or_nonempty (A.On s) with
  | inl h =>
    have hz : rate (fun x : A.On s => r ≤ A.rawRank D x.val) = 0 := by simp [rate]
    rw [hz]
    exact add_nonneg (rate_nonneg _) (by positivity)
  | inr h =>
    rw [A.rank_law D s (fun j => r ≤ j)]
    exact (A.pick s).fraction D (fun i => unif (atIndex s i)) F T odd hi S covers
      (fun i => detect _ (positions s i).property) window small r

end ArrayData
end ECPoints.PowerLocal.Replacement

#print axioms ECPoints.PowerLocal.Replacement.ArrayData.given_mask
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.rank_law
#print axioms ECPoints.PowerLocal.Replacement.ArrayData.tail_on
