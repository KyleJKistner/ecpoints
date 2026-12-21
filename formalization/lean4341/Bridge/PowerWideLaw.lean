import Bridge.PowerWideHistory

/-!
# Width-two tails with unequal initial histories

Each block has its own number of selected primes and its own initial
rank bound. Finite mixtures need no common lower bound on the block
weights. Failed histories are charged at their original mass.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000
namespace ECPoints.PowerLocal
open Selmer.Support Module
open OAI.NumberTheory.RankCircuits.XL North
open Global.NorthBridge
open scoped Classical

variable (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes)
  (d : ℕ) (odd : 3 ≤ p.val)

structure WideBlock where
  Ω : Type
  [sample : Fintype Ω]
  H : Type
  [states : Fintype H]
  μ : Ω → ℚ
  pos : ∀ ω, 0 ≤ μ ω
  height : ℕ → Ω → ℕ
  alive : ℕ → Ω → Prop
  history : ℕ → Ω → H
  m : ℕ
  start : ℕ
  initial : ∀ ω, height 0 ω ≤ start
  sufficient : (2:ℚ)^start ≤ 3^m
  law : ∀ i < m, ∀ y,
    let s := Finset.univ.filter (fun ω => history i ω = y)
    (∀ ω ∈ s, ¬ alive (i+1) ω) ∨
    Nonempty (WideCell E p d s μ (height i) (height (i+1)) (alive i) (alive (i+1)))

attribute [instance] WideBlock.sample WideBlock.states


namespace WideBlock
variable {E p d} (b : WideBlock E p d)

def weight : ℚ := ∑ ω, b.μ ω

def lost : ℚ := mass b.μ (fun ω => ¬ b.alive b.m ω)

def upper (n : ℕ) : ℚ := mass b.μ (fun ω => n ≤ b.height b.m ω)

include odd in
theorem bound (n : ℕ) : b.upper n ≤ b.lost + (13/2) * b.weight / 2^n := by
  have hq : 3 ≤ (Fintype.card (ZMod p) : ℚ) := by
    rw [ZMod.card]
    exact_mod_cast odd
  refine OneClass.tail_le hq b.pos b.history b.height b.alive b.m b.start b.initial
    ?_ le_rfl b.sufficient n
  intro i hi y
  rcases b.law i hi y with killed | c
  · exact Or.inl killed
  · exact WideCell.dominated odd c.some

end WideBlock

variable {E p d} {ι : Type*} [Fintype ι] (B : ι → WideBlock E p d)

include odd in
theorem mixed_bound (n : ℕ) :
    ∑ i, (B i).upper n ≤ (∑ i, (B i).lost) + (13/2) * (∑ i, (B i).weight) / 2^n := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => (B i).bound odd n
  rwa [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum] at h

end ECPoints.PowerLocal
#print axioms ECPoints.PowerLocal.mixed_bound
