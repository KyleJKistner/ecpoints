import MRField.Alternatives
import MRField.Disintegrate
import Mathlib.Data.Finset.Sort

/-!
# Choosing split directions from an arithmetic experiment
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

variable {l : ℕ}


def ordinal (t : Key (Arch.number k) n (Kind A)) := t.elim (fun _ => 0) Prod.fst

theorem recover {t : Key (Arch.number k) n (Kind A)} (ht : fresh Auxiliary.split t) :
    (Sum.inr (ordinal t,none) : Key (Arch.number k) n (Kind A)) = t := by
  rcases t with a|⟨j,b⟩
  · exact False.elim ht
  change b = none at ht
  subst b
  rfl

def intervals := (e.T.filter (fresh Auxiliary.split)).image ordinal

theorem mem_intervals : j ∈ e.intervals ↔ Sum.inr (j,none) ∈ e.T := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    rw [recover (mem_filter.mp ht).2]
    exact (mem_filter.mp ht).1
  · intro h
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem supply : b/2*i ≤ (e.intervals.card:ℝ) := by
  have h : Set.InjOn (ordinal (k := k) (n := n) (A := A))
      (e.T.filter (fresh Auxiliary.split)) := by
    intro u hu v hv he
    exact (recover (mem_filter.mp hu).2).symm.trans
      ((congrArg (fun z => Sum.inr (z,none)) he).trans (recover (mem_filter.mp hv).2))
  rw [intervals,card_image_iff.mpr h]
  exact e.ready.supply

structure Axes (l : ℕ) where
  which : Fin l → ℕ
  order : StrictMono which
  present : ∀ j, Sum.inr (which j,none) ∈ e.T

def first (h : l ≤ e.intervals.card) : e.Axes l where
  which z := e.intervals.orderEmbOfFin rfl (Fin.castLE h z)
  order := fun _ _ he => (e.intervals.orderEmbOfFin rfl).strictMono he
  present z := e.mem_intervals.mp (e.intervals.orderEmbOfFin_mem rfl _)

end Experiment

theorem Series.enough (T : Series s c E a b J ε) (hb : 0 < b) (l : ℕ) :
    ∀ᶠ d in atTop, l ≤ (T.trial d).intervals.card := by
  have ht : Tendsto (fun d => b/2*(T.index d:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp T.long).const_mul_atTop (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop (l:ℝ))] with d hd
  exact_mod_cast hd.trans (T.trial d).supply

end Sampling
end MRField
#print axioms MRField.Sampling.Series.enough
