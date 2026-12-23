import MRField.Panel
import MRField.ArraySequence

/-!
# Applying the record law to the actual conditioned prime sets

Every extracted sequence retains its prime estimates at all fixed
budgets. The options themselves can change at every stage.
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


variable {δ : ℝ} {l : ℕ}

def Experiment.retain (e : Experiment s c E x U a b i J ε)
    (P : Character k → Prop)
    (hd : Uniform.Dense δ (fun z => e.event z ∧ P (e.character z))) :
    Experiment s c (fun χ => E χ ∧ P χ) x U a b i J δ where
  ν := e.ν
  fixed := e.fixed
  T := e.T
  ready := e.ready
  degrees := e.degrees
  options := e.options
  density := by
    simp only [e.event_character,and_assoc] at hd
    exact hd
  scale := e.scale

namespace Series
variable (T : Series s c E a b J ε)

theorem retain (P : Character k → Prop)
    (hd : ∃ᶠ d in atTop, Uniform.Dense δ
      (fun z => (T.trial d).event z ∧ P ((T.trial d).character z))) :
    Nonempty (Series s c (fun χ => E χ ∧ P χ) a b J δ) := by
  choose q hq using frequently_atTop.mp hd
  have ht : Tendsto q atTop atTop := tendsto_atTop_mono (fun d => (hq d).1) tendsto_id
  exact ⟨⟨T.height ∘ q,T.index ∘ q,T.cutoff ∘ q,
    fun d => (T.trial (q d)).retain P (hq d).2,T.high.comp ht,T.long.comp ht,T.large.comp ht,
    fun D h => ht.eventually (T.ample D h),
    fun N _ C h => ht.eventually (T.estimates N C h)⟩⟩

structure Family (l : ℕ) where
  stage : ℕ → ℕ
  grows : Tendsto stage atTop atTop
  dirs : ∀ d, (T.trial (stage d)).Axes l
  panels : ∀ d, (dirs d).Panel (T.trial (stage d)).event

theorem family (hb : 0 < b) (l : ℕ) : Nonempty (T.Family l) := by
  choose q hq using frequently_atTop.mp (T.enough hb l).frequently
  let r := fun d => (T.trial (q d)).first (hq d).2
  exact ⟨⟨q,tendsto_atTop_mono (fun d => (hq d).1) tendsto_id,r,fun d => (r d).actual.some⟩⟩

namespace Family
variable {T} (D : T.Family l)

def sequence (he : 0 < ε) : Arrays.Sequence l ε where
  X d := (D.panels d).OptionAt
  finite d := (D.panels d).option_finite
  available d := (D.panels d).option_exists he.le
  event d := (D.panels d).favorable
  dense d := (D.panels d).positive

theorem character (he : 0 < ε) (d : ℕ) (z : ∀ i, (D.sequence he).X d i) :
    (D.sequence he).event d z ↔
      (D.panels d).χ z ∈ marks k n (T.height (D.stage d)) ∧ E ((D.panels d).χ z) :=
  (D.panels d).favorable_iff z

theorem unlikely (hn : 1 < n) (M : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ d in atTop, (T.trial (D.stage d)).NoCollisions M τ :=
  D.grows.eventually (T.distinct hn M hτ)

theorem uniform {N : ℕ} [NeZero N] {C τ : ℝ} (hc : 2 ≤ C) (ht : 0 < τ) :
    ∀ᶠ d in atTop,
      Budget L N (T.cutoff (D.stage d)) (T.height (D.stage d)) C (T.index (D.stage d)) ∧
        8 * width (T.index (D.stage d)) < τ :=
  D.grows.eventually (T.uniform hc ht)

end Family
end Series
end Sampling
end MRField
#print axioms MRField.Sampling.Series.retain
#print axioms MRField.Sampling.Series.Family.sequence
