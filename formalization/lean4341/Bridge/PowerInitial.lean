import Bridge.PowerStage

/-!
# The initial-rank bound before any selected prime is exposed

The cost of each unmasked effective prime is its Frobenius width.
The term c₃ depends only on E and p. The argument uses restriction
to effective primes, without a model for any unobserved random data.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
set_option synthInstance.maxHeartbeats 205000
namespace ECPoints.PowerLocal
open OAI.NumberTheory.RankCircuits.XL North Gal Reef
open ECPoints.Global.NorthBridge
open ECPoints.Local.Points
open Selmer Primitive ContinuousFibre ArithDual.Audit ResidualRows
open scoped Matrix Topology ECPoints.Tate Fin.CommRing

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p q : Nat.Primes)
open Module ECPoints.PrimePowerSwitch
open scoped Classical
variable (d : ℕ) (K : Coef.Model p.val (p.val^(d+1)))
  (α : North.GQ →* Multiplicative (ZMod (p.val^(d+1))))

local notation "W" => localSpace E p q d α
local notation "U" => Curve.unramifiedAt E p q
local notation "k" => ZMod p
local notation "A" => Higher.tupleSel E p d (decoded p d α)

open MarkedData
local notation "C" => Multiplicative (ZMod (p.val^(d+1)))
variable (lcα : IsLocallyConstant α) (odd : 3 ≤ p.val)
open Filter
variable (T : Set Nat.Primes)
local notation "r" => Curve.restrictAt E p q
local notation "X" => stage E p d α T
local notation "Y" => stage E p d α (insert q T)
local notation "F" => retainedEffective E p d α

theorem bad_finite : {v | bad E p v}.Finite :=
  (show {v | ¬ Ramification.Good E v}.Finite from
    eventually_cofinite.mp (Curve.good_cofinite E)).insert p

def c₃ : ℕ := finrank (k) (Curve.relaxed E p (bad_finite E p).toFinset)

theorem restriction_cost (S : Submodule (k) (Curve.residualH1 E p)) [Finite S]
    (Z : Finset Nat.Primes)
    (hr : ∀ v ∈ Z, finrank (k) (S.map (Curve.restrictAt E p v)) ≤ width E p v)
    (hu : ∀ v, ¬ bad E p v → v ∉ Z → ∀ x ∈ S, Curve.restrictAt E p v x ∈ Curve.unramifiedAt E p v) :
    finrank (k) S ≤ c₃ E p + ∑ v ∈ Z, width E p v := by
  induction Z using Finset.induction_on generalizing S with
  | empty =>
    rw [Finset.sum_empty,add_zero]
    let := Curve.relaxed_finite E p (bad_finite E p).toFinset
    apply Submodule.finrank_mono
    intro x hx
    exact (Curve.mem_relaxed E p _ x).mpr fun v hv =>
      hu v (fun h => hv ((bad_finite E p).mem_toFinset.mpr h)) (Finset.notMem_empty v) x hx
  | @insert v Z hv ih =>
    let L := S ⊓ LinearMap.ker (Curve.restrictAt E p v)
    have le : L ≤ S := inf_le_left
    have : Finite L := Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
    have hi : finrank (k) L ≤ c₃ E p + ∑ w ∈ Z, width E p w := by
      apply ih L
      · intro w hw
        let := Curve.finite_at E p w
        exact (Submodule.finrank_mono (Submodule.map_mono le)).trans
          (hr w (Finset.mem_insert_of_mem hw))
      · intro w hb hn x hx
        by_cases e : w = v
        · subst w
          rw [LinearMap.mem_ker.mp hx.2]
          exact Submodule.zero_mem _
        exact hu w hb (by simpa only [Finset.mem_insert,not_or] using And.intro e hn) x hx.1
    rw [← localization_rank (Curve.restrictAt E p v) S,Finset.sum_insert hv]
    exact (Nat.add_le_add (hr v (Finset.mem_insert_self _ _)) hi).trans_eq (by omega)


include odd lcα in
theorem initial_cost (Z : Finset Nat.Primes) (hz : ∀ v, v ∈ Z ↔ v ∈ (F) \ T) :
    finrank (k) (X) ≤ c₃ E p + ∑ v ∈ Z, width E p v := by
  let := stage_finite E p d α lcα odd T
  apply restriction_cost E p (X) Z
  · intro v hv
    let := Curve.finite_at E p v
    have ht := (hz v).mp hv
    have hl : (X).map (Curve.restrictAt E p v) ≤ localSpace E p v d α := by
      rintro _ ⟨x,hx,rfl⟩
      have h := (mem_stage E p d α T x).mp hx v
      rwa [stageAt,ite_eq_right ht.2] at h
    exact (Submodule.finrank_mono hl).trans_eq (intrinsic_width E p v d α odd lcα ht.1.1)
  · intro v hb hn x hx
    rw [← stage_inactive E p v d α lcα odd T hb (fun h => hn ((hz v).mpr h))]
    exact (mem_stage E p d α T x).mp hx v

theorem width_le_two (v : Nat.Primes) : width E p v ≤ 2 := by
  unfold width
  exact (Submodule.finrank_le _).trans_eq (action_dim p)

include odd lcα in
theorem initial_counts (Z : Finset Nat.Primes) (hz : ∀ v, v ∈ Z ↔ v ∈ (F) \ T) :
    finrank (k) (X) ≤ c₃ E p + (Z.filter (fun v => width E p v = 1)).card +
      2 * (Z.filter (fun v => width E p v = 2)).card := by
  have hb (v : Nat.Primes) : width E p v =
      (if width E p v = 1 then (1 : ℕ) else 0) + if width E p v = 2 then 2 else 0 := by
    have := width_le_two E p v
    split_ifs <;> omega
  refine (initial_cost E p d α lcα odd T Z hz).trans_eq ?_
  rw [Finset.sum_congr rfl (fun v (_ : v ∈ Z) => hb v),Finset.sum_add_distrib,
    ← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const]
  simp only [smul_eq_mul,mul_one,add_assoc,mul_comm 2]

end ECPoints.PowerLocal

#print axioms ECPoints.PowerLocal.restriction_cost
#print axioms ECPoints.PowerLocal.initial_cost
#print axioms ECPoints.PowerLocal.initial_counts
