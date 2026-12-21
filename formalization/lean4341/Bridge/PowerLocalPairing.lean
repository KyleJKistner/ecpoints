import Bridge.PowerLocalStep
import Bridge.PowerAt
import Bridge.NorthVanishing

/-!
# The local scalar pairing for the higher diagram

Use the chart at precision one with no auxiliary labels. Its residual
orthogonality is then a theorem at every retained place. The cup on
degree-one classes is symmetric because the coefficient form is skew.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 180000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global.NorthBridge
open Selmer Primitive ContinuousFibre ResidualRows ArithDual Bar
open Selmer.SwitchRing.Frame
open Module
open scoped Matrix Topology ECPoints.Tate Classical

section Cup
variable {k W Γ : Type*} [Field k] [StarRing k] [TrivialStar k]
  [AddCommGroup W] [Module k W] [Group Γ] {L : Γ →* Module.End k W}
  {N : Γ → Filter Γ} {χ : Γ →* k} {f : Translation.Form k W}
  (act : LC₁ N L) (H : ScalarRealization.Conditions χ N)
  (sim : ∀ g x y, f.pair (L g x) (L g y) = χ g * f.pair x y)

theorem symmetric_cup (x y : PlaceH1 L N) :
    localCup act H sim x y = localCup act H sim y x := by
  obtain ⟨a,rfl⟩ := (placeBoundaries L N).mkQ_surjective x
  obtain ⟨b,rfl⟩ := (placeBoundaries L N).mkQ_surjective y
  rw [localCup_apply,localCup_apply,← sub_eq_zero,← map_sub]
  apply (H.cls_zero _).mpr
  refine ⟨H11 f a.val b.val,?_,?_⟩
  · intro g
    exact ((a.property.1 g).and (b.property.1 g)).mono fun t h => by
      rw [H11,H11,h.1,h.2]
  · change s1 χ (H11 f a.val b.val) = cup11 f L a.val b.val - cup11 f L b.val a.val
    have h := local_flip11 f L χ sim a.val b.val
    rw [star_trivial,a.property.2,b.property.2] at h
    rw [h]
    funext g t
    simp [H21,H12]

end Cup

abbrev coordinates (p : Nat.Primes) : Curve.Coordinates p :=
  LinearEquiv.finTwoArrow (ZMod p) (ZMod p)

namespace Presentation
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes} {d : ℕ}
  {α : North.GQ →* Multiplicative (ZMod (p.val^(d+1)))}
  (D : Presentation E p d α) (K : Coef.Model p.val (p.val^(d+1)))
  (quiet : Set D.s) (hquiet : ∀ v ∈ quiet, Quiet E p v.val)
  (odd : 3 ≤ p.val) (v : D.s)

local notation "G" => Higher.diagram E p d D.hp D.good K D.χ D.lc D.M quiet
local notation "R" => Higher.local_rep E p d D.hp D.good K D.χ
local notation "q" => v.val
local notation "P" => movePositive p (Eq.symm ((R) (q))) (Diagram.pos (G) v)
local notation "B" => Curve.localPairing E p (q) (coordinates p)

include hquiet in
theorem residual_good :
    (P).Good (Curve.volume p (coordinates p)) (Curve.localScalar p (q)) := by
  let Y := Higher.computedSites E p d D.hp D.good K D.χ D.lc D.M quiet
    (ι := Empty) (fun _ => 0) (fun i => i.elim) (fun _ _ _ => Subsingleton.elim _ _)
    (m := 1) one_pos hquiet
    (fun w _ => Higher.pair_at E p d D.hp D.good K D.χ D.lc w.val 1 one_pos) v
  have h := Y.chart.good₀
  change ((G).pos v).Good (form (ZMod p))
    ((smallChar K.C (Higher.multiplier E p d D.hp D.good K)).comp
      (Global.Prime.loc point D.s (q))) at h
  rw [Higher.small,Global.Prime.scalar] at h
  exact movePositive_good p ((R) (q)).symm ((G).pos v) h

include hquiet in
theorem condition_isotropic (x : Curve.classesAt E p (q))
    (hx : x ∈ D.conditions K quiet (q)) (y : Curve.classesAt E p (q))
    (hy : y ∈ D.conditions K quiet (q)) : (B) x y = 0 := by
  rw [D.inside K quiet v] at hx hy
  exact ArithDual.Audit.positive_zero (Curve.local_lc E p (q)) (Curve.scalar_conditions p (q))
    (Curve.volume_sim E p (q) (coordinates p)) (P)
    (D.residual_good K quiet hquiet v) x hx y hy

include odd hquiet in
theorem condition_perp (x : Curve.classesAt E p (q)) :
    x ∈ D.conditions K quiet (q) ↔ ∀ y ∈ D.conditions K quiet (q), (B) x y = 0 := by
  by_cases h : v ∈ quiet
  · let := quiet_classes E p odd (hquiet v h)
    exact iff_of_true ((Subsingleton.elim x 0).symm ▸ Submodule.zero_mem _)
      (fun y _ => by rw [Subsingleton.elim x 0,map_zero]; rfl)
  apply Curve.self_perp E p (q) (coordinates p) _ (D.condition_isotropic K quiet hquiet v)
  rw [Curve.unramified_all E p (q) odd,D.retained_rank K quiet v h]
  by_cases hv : v.val = p
  · rw [ite_eq_left hv,ite_eq_left (congrArg Subtype.val hv)]
  · rw [ite_eq_right hv,ite_eq_right (show v.val.val ≠ p.val from fun h => hv (Subtype.ext h))]

end Presentation
end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.symmetric_cup
#print axioms ECPoints.PowerLocal.Presentation.condition_perp
