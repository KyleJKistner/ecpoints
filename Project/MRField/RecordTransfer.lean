import MRField.ArrayCollisions

/-!
# Transferring record statements between the finite prime sets and a limit

A positive finite-record event in the limit occurs with distinct
primes at the requested positions. The converse transfer is for
implications, without a positive lower bound on the antecedent.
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


namespace Series.Family
open Arrays MeasureTheory
variable {T : Series s c E a b J ε} {l M : ℕ} (D : T.Family l) (he : 0 < ε)
  {Γ Λ : Type} [Fintype Γ] [Fintype Λ] (m : (D.sequence he).Program Γ Λ)
  {g : Filter ℕ} [g.NeBot] {θ : ProbabilityMeasure (Records l Γ Λ)}
  {f : Fin l → Fin M → ℕ} {R W : Set (Records l Γ Λ)}

abbrev Draws (d : ℕ) := Options ((D.sequence he).X d)

def observe (d : ℕ) (z : D.Draws he d) : Records l Γ Λ :=
  ((m d).rules ((D.sequence he).event d)).record z

omit [Fintype Γ] [Fintype Λ] in
theorem prob_record (d : ℕ) (hr : MeasurableSet R) :
    ((D.sequence he).law m d : Measure (Records l Γ Λ)).real R =
      (draw ((D.sequence he).X d)).real {z | D.observe he m d z ∈ R} := by
  let r := (m d).rules ((D.sequence he).event d)
  change ((draw ((D.sequence he).X d)).map r.record).real R = _
  rw [Measure.real,Measure.map_apply r.measurable hr]
  rfl

theorem transfer (hn : 1 < n) (le : g ≤ atTop)
    (lim : Tendsto ((D.sequence he).law m) g (𝓝 θ))
    (hf : ∀ j, Function.Injective (f j)) (hr : IsClopen R) (hw : IsClopen W)
    (h : ∀ᶠ d in g, ∀ z, D.apart he f d z → D.observe he m d z ∈ R → D.observe he m d z ∈ W) :
    R ≤ᵐ[(θ : Measure (Records l Γ Λ))] W := by
  apply MRChecks.Compact.implication lim hr hw
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _
    ((D.collision he hn hf).mono_left le)
  filter_upwards [h] with d hd
  rw [D.prob_record he m d (hr.isOpen.measurableSet.diff hw.isOpen.measurableSet)]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun z hz ha => hz.2 (hd z ha hz.1)

omit [g.NeBot] in
theorem realization (hn : 1 < n) (le : g ≤ atTop)
    (lim : Tendsto ((D.sequence he).law m) g (𝓝 θ))
    (hf : ∀ j, Function.Injective (f j)) (hr : IsClopen R)
    (hp : 0 < (θ : Measure (Records l Γ Λ)) R) :
    ∀ᶠ d in g, ∃ z, D.apart he f d z ∧ D.observe he m d z ∈ R := by
  have hpos : 0 < (θ : Measure (Records l Γ Λ)).real R :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hh := (D.collision he hn hf).mono_left le
  filter_upwards [hh.eventually_lt (MRChecks.Compact.mass lim hr) hpos] with d hd
  change (draw ((D.sequence he).X d)).real _ <
    ((D.sequence he).law m d : Measure (Records l Γ Λ)).real R at hd
  rw [D.prob_record he m d hr.isOpen.measurableSet] at hd
  by_contra! h
  apply hd.not_ge
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun z hz ha => h z ha hz

end Series.Family
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Family.transfer
#print axioms MRField.Sampling.Series.Family.realization
