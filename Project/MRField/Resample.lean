import MRField.Scenario
import MRField.LabelLaw
import MRField.Assembled

/-!
# The reserve-prime estimate for genuine characters of a selected experiment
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

abbrev Vector := Box (kind s c) s.S U i e.T

abbrev Slot (t : e.T) := Word.option (tag (kind s c) U i) (good s.S) t.val

abbrev New (s : Setup h n) (c : Atom (Arch.number k) n → A) (U : ℝ) (i j : ℕ) :=
  Opening (kind s c) s.S U i j none

def entry (hj : Sum.inr (j,none) ∈ e.T) : e.T := ⟨_,hj⟩

def assembled (z : e.Vector) := s.s.assemble (realize (kind s c) s.S U i e.ν e.ready.uniq z).val

def character (z : e.Vector) := (Arch.idele k).symm (e.assembled z)

def site (z : e.Vector) (t : e.T) := (z t).val.1

def places (z : e.Vector) (d : I → e.T) := e.site z ∘ d

theorem availability (hj : Sum.inr (j,none) ∈ e.T) :
    Nonempty (New s c U i j) ∧ Finite (New s c U i j) :=
  e.options (e.entry hj)

theorem other (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T)
    (d : I ↪ e.T) (ho : ∀ u, d u ≠ e.entry hj) :
    Other s.S (e.places z d) U x i j :=
  prepare e.scale.lower e.ready e.degrees hj d d.injective
    (fun u he => ho u (Subtype.ext he)) (fun u => z (d u))

theorem length (d : I ↪ e.T) : (Fintype.card I:ℝ) ≤ a*i := by
  refine le_trans ?_ e.ready.length
  exact_mod_cast (Fintype.card_le_of_injective _ d.injective).trans_eq (Fintype.card_coe _)

theorem poles (z : e.Vector) (d : I → e.T) :
    ∃ α : I → (Arch.number k)ˣ, ∀ u, Pole s.S (e.places z d u) (α u) :=
  Classical.axiomOfChoice fun u => s.fixed.pole (z (d u)).prop.2

def vary (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T) (w : New s c U i j) : e.Vector :=
  Function.update z (e.entry hj) w

theorem replace (hn : 1 < n) (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T)
    [Fintype (New s c U i j)] (d : I ↪ e.T) (ho : ∀ u, d u ≠ e.entry hj)
    {α : I → (Arch.number k)ˣ} (ha : ∀ u, Pole s.S (e.places z d u) (α u))
    (f : (I → qbar) → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    |(𝔼 w : New s c U i j, f (labels (e.places z d) α
        (Arch.idele k (e.character (e.vary z hj w))))) -
      𝔼 y : GroupOf I n, f (values y)| ≤ 8*width i := by
  have hm (w : New s c U i j) : e.assembled (e.vary z hj w) =
      except s.s e.ν z (e.entry hj) * s.s.lift w.val.1 w.val.2 :=
    by
      unfold assembled vary
      convert product_update s.s (ν := e.ν) e.ready.uniq z (e.entry hj) w using 1
      · congr 4 <;> exact Subsingleton.elim ..
      · rfl
  simp only [character,MulEquiv.apply_symm_apply,hm]
  exact Auxiliary.replace (c := c) hn e.scale (e.other z hj d ho) (e.length d) ha
    (except_pow s.s e.fixed z (e.entry hj)) f hf

theorem conditioned (hn : 1 < n) (z : e.Vector) (hj : Sum.inr (j,none) ∈ e.T)
    [Fintype (New s c U i j)] (d : I ↪ e.T) (ho : ∀ u, d u ≠ e.entry hj)
    {α : I → (Arch.number k)ˣ} (ha : ∀ u, Pole s.S (e.places z d u) (α u))
    (B : Finset (GroupOf I n)) (hb : B.Nonempty)
    (f : GroupOf I n → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    |(𝔼 w : {w : New s c U i j // atSlot n α w ∈ B}, f (atSlot n α w.val)) -
      𝔼 y ∈ B, f y| ≤ 8*width i := by
  have hL := Auxiliary.law (c := c) hn e.scale (e.other z hj d ho) (e.length d) ha
  convert hL.conditional B hb f hf using 1
  congr 6 <;> exact Subsingleton.elim ..

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.replace
#print axioms MRField.Sampling.Experiment.conditioned
