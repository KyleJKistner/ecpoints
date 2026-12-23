import MRField.SplitHistory
import MRField.Resample

/-!
# The original global character in a pointed experiment

A single offset accounts for all factors held fixed. The generator
used to define the local character is also used in the old history.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace MRField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CFT NumberField Filter
open scoped Classical

namespace Sampling
open Primes Ray Auxiliary Sites Euler Primes.Cells
open scoped Topology
variable {k : Type} [Field k] [NumberField k]
  {L : IntermediateField ℚ ℂ} [NumberField L] {h : Arch.number k ≤ L}
  {p m n : ℕ} [hp : Fact p.Prime] [NeZero n] {s : Setup h n}
  {A : Type} {c : Atom (Arch.number k) n → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {E : Character k → Prop}

namespace Experiment
open Symbols Finset
open scoped BigOperators
variable (e : Experiment s c E x U a b i J ε) {I : Type} [Fintype I]

variable {G : Type} [Group G] [Fintype G] {N : ℕ} [NeZero N]
  {R : Finset Nat.Primes} {C : ℝ} {ρ : GK L →* G}
  {α : I → (Arch.number k)ˣ}


theorem protection (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T)
    (d : I ↪ e.T) (ho : ∀ u, d u ≠ e.entry hj) :
    Shield s c (e.places z d) (exclude s.S (e.places z d) ∅) U x i j :=
  Shield.old s c (e.other z hj d ho) e.scale.lower e.scale.enough

theorem translate_all (hn : 1 < n) (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T)
    (d : I ↪ e.T) (ho : ∀ u, d u ≠ e.entry hj)
    (ha : ∀ u, Pole s.S (e.places z d u) (α u)) :
    ∃ y : GroupOf I n, ∀ w : New s c U i j,
      labels (e.places z d) α (Arch.idele k (e.character (e.vary z hj w))) =
        values (y / atSlot n α w) := by
  obtain ⟨y,hy⟩ := offsets (e.places z d) α (except_pow s.s e.fixed z (e.entry hj))
  refine ⟨y,fun w => ?_⟩
  have hm : e.assembled (e.vary z hj w) =
      except s.s e.ν z (e.entry hj) * s.s.lift w.val.1 w.val.2 := by
    unfold assembled vary
    convert product_update s.s (ν := e.ν) e.ready.uniq z (e.entry hj) w using 1
    · congr 4; exact Subsingleton.elim ..
    · rfl
  rw [character,MulEquiv.apply_symm_apply,hm]
  exact translate hn (zero_lt_one.trans_le e.scale.lower) (e.other z hj d ho) ha w hy

omit [Fintype G] in
theorem joint_values (hn : 1 < n) (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T)
    (d : I ↪ e.T) (ho : ∀ u, d u ≠ e.entry hj)
    (ha : ∀ u, Pole s.S (e.places z d u) (α u))
    (r : Shield s c (e.places z d) R U x i j) (hd : n ∣ N) :
    ∃ y : GroupOf I n, ∀ u : HistoryTrial s α ρ N R U i j,
      labels (e.places z d) α (Arch.idele k (e.character (e.vary z hj
        (r.take hn (zero_lt_one.trans_le e.scale.lower) hd u)))) =
        values (y / (r.read α ρ u).val.2) := by
  obtain ⟨y,hy⟩ := e.translate_all hn z hj d ho ha
  refine ⟨y,fun u => ?_⟩
  rw [hy,r.projection hn _ hd ha u]

theorem joint_mean (hn : 1 < n) (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T)
    (d : I ↪ e.T) (ho : ∀ u, d u ≠ e.entry hj)
    (ha : ∀ u, Pole s.S (e.places z d u) (α u))
    (r : Shield s c (e.places z d) R U x i j) (hd : n ∣ N)
    (budget : Budget L N U x C i) (hq : IsLocallyConstant ρ)
    (he : ∀ g : G, g ^ N = 1) (hs : Quiet ρ R)
    (hg : (Nat.card (History s α ρ) : ℝ) ≤ C^i) (hr : (R.card : ℝ) ≤ C^i) :
    ∃ y : GroupOf I n, ∀ (B : Finset (History s α ρ)), B.Nonempty →
      ∀ f : G → (I → qbar) → ℝ, (∀ g a, 0 ≤ f g a ∧ f g a ≤ 1) →
      |(𝔼 u : {u : HistoryTrial s α ρ N R U i j // r.read α ρ u ∈ B},
        f (r.read α ρ u.val).val.1 (labels (e.places z d) α (Arch.idele k
          (e.character (e.vary z hj (r.take hn (zero_lt_one.trans_le e.scale.lower) hd u.val)))))) -
        𝔼 g ∈ B, f g.val.1 (values (y / g.val.2))| ≤ 8 * width i := by
  obtain ⟨y,hy⟩ := e.joint_values (ρ := ρ) hn z hj d ho ha r hd
  refine ⟨y,fun B hb f hf => ?_⟩
  simp only [hy]
  have hL := r.law hd ha budget hq he hs hg hr
  exact hL.conditional B hb (fun g => f g.val.1 (values (y / g.val.2))) (fun _ => hf _ _)

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.joint_mean
