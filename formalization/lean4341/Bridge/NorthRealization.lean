import Bridge.NorthGeneration
import Bridge.NorthJoint

/-!
# Constructing admissible full-inertia baselines

Keep all the old local restrictions and introduce a fresh set of pairs.
The first marks give the new baseline. Their differences give the switches.
The same pairs match at the actual retained primes of the new baseline.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 7200
namespace ECPoints.Global.NorthBridge
open OAI.NumberTheory.Transcendence Arith Arith.Local
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.XL Reef
open Function Filter Topology Procyclic Arithmetic
open ECPoints.Curve
open scoped Classical ECPoints.Tate
open Additive Selmer.Primitive
open Selmer Selmer.SwitchRing.Frame.Arithmetic
open MarkedData
open scoped Fin.CommRing

open Signed SwitchInput PrimeSwitch

namespace Pairs
variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {p : Nat.Primes}
  {t : Set Nat.Primes} {ι : Type} (B : Pairs E p t ι)
  (χ : Additive (GKS (supQ t)) →+ Fin p.val)
  (hc : LC₁ (𝓝) (fun g => χ (ofMul g)))
  [Fintype ι] (ht : t.Finite) (hp : p ∈ t)
  (good : ∀ q ∉ t, Ramification.Good E q)

local notation "ψ" => total (B.base χ) B.delta (0 : ι → Fin p.val)

def start := Signed.absolute p (ψ)
local notation "α₀" => B.start χ

include hc in
lemma start_lc : LC₁ (𝓝) (fun g => (α₀) (ofMul g)) :=
  fun g => ((π_continuous B.support).tendsto g).eventually (B.total_lc χ hc 0 _)

include hp good in
lemma start_retained : PrimeSwitch.retained p (α₀) E ⊆ t := by
  intro q h
  change q ∈ active E p (B.level χ 0) ∨ bad E p q at h
  rw [B.level_active χ 0] at h
  exact B.cyclic_retained χ 0 hp good h

def restrictStart (hp : p ∈ t) (good : ∀ q ∉ t, Ramification.Good E q) :
    Pairs E p (PrimeSwitch.retained p (α₀) E) ι where
  first := B.first
  second := B.second
  first_inj := B.first_inj
  second_inj := B.second_inj
  apart := B.apart
  first_out i h := B.first_out i (B.start_retained χ hp good h)
  second_out i h := B.second_out i (B.start_retained χ hp good h)
  first_quiet := B.first_quiet
  second_quiet := B.second_quiet
  matched i q hq := B.matched i q (B.start_retained χ hp good hq)

local notation "D₀" => B.restrictStart χ hp good

lemma start_loc (q : Nat.Primes) (j : North.GLoc q) :
    (α₀) (ofMul (North.loc q j)) = (ψ) (ofMul (Prime.loc point B.support q j)) :=
  congrArg (fun g => (ψ) (ofMul g)) (loc_square B.support q j)

theorem start_uses : Uses (α₀) (D₀) := by
  constructor
  · intro i j hj
    refine (B.start_loc χ (B.first i).q j).trans ((B.first_inertia χ 0 i hj).trans ?_)
    rw [Pi.zero_apply,sub_zero,one_mul]
    rfl
  · intro i j hj
    refine (B.start_loc χ (B.second i).q j).trans ((B.second_inertia χ 0 i hj).trans ?_)
    rw [Pi.zero_apply,zero_mul]

theorem start_inertia (e : ι → Fin p.val) {q : Nat.Primes} (hq : q ∉ B.selected)
    (j : North.GLoc q) (hj : j ∈ North.inertia q) :
    changed (α₀) (D₀) e (ofMul (North.loc q j)) =
      Signed.absolute p χ (ofMul (North.loc q j)) := by
  rw [PrimeSwitch.other_inertia (α₀) (D₀) e hq hj,start_loc,B.other_inertia χ 0 hq hj]
  exact congrArg (fun g => χ (ofMul g)) (loc_square t q j).symm

variable (old : ∀ i, (B.first i).Vanishes t)
include old

theorem start_at (e : ι → Fin p.val) {q : Nat.Primes} (hq : q ∈ t) (j : North.GLoc q) :
    changed (α₀) (D₀) e (ofMul (North.loc q j)) =
      Signed.absolute p χ (ofMul (North.loc q j)) := by
  rw [changed_apply,Finset.sum_eq_zero,add_zero,start_loc,B.old_loc χ 0 old hq]
  · exact congrArg (fun g => χ (ofMul g)) (loc_square t q j).symm
  intro i _
  change e i * ((B.second i).character _ - (B.first i).character _) = 0
  rw [B.matched i q hq j,sub_self,mul_zero]

include ht hp good hc in
theorem start_same (odd : 2 < p.val) (i : ι) :
    tupleSel E p (α₀) = tupleSel E p (Signed.absolute p χ) := by
  let D := B.input χ hc ht hp good i
  apply transfer E p D odd B.subset χ hc (ψ) (B.total_lc χ hc 0)
  intro v hv g
  have h : v.val ∈ t := by_contra fun hn => hv ((B.partition v).mpr hn)
  exact B.old_loc χ 0 old h g

end Pairs
end ECPoints.Global.NorthBridge

#print axioms ECPoints.Global.NorthBridge.Pairs.start_uses
#print axioms ECPoints.Global.NorthBridge.Pairs.start_same
