import MRField.WindowChoice

/-!
# Alternative consequences of a sequence with positive mass

Either arbitrarily many distinct lengths occur on a positive fraction
of every sufficiently late experiment, or a fixed window survives on a
new sequence with uniform density.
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


namespace Series
open MRChecks.Windows Finset

variable (T : Series s c E a b J ε) (f : Character k → Finset ℕ)

def manyLengths (T : Series s c E a b J ε) (f : Character k → Finset ℕ) :=
  ∀ d : ℕ, ∀ᶠ v in atTop, Uniform.Dense (ε/2)
    (fun z => (T.trial v).event z ∧ d < (f ((T.trial v).character z)).card)

theorem truncate (h : ¬T.manyLengths f) :
    ∃ d : ℕ, Nonempty (Series s c (fun χ => E χ ∧ (f χ).card ≤ d) a b J (ε/2)) := by
  unfold manyLengths at h
  rw [not_forall] at h
  obtain ⟨d,hd⟩ := h
  refine ⟨d,T.retain _ ?_⟩
  intro hn
  apply hd
  filter_upwards [hn] with v hv
  let e := T.trial v
  let _ (t : e.T) : Fintype (e.Slot t) := @Fintype.ofFinite _ (e.options t).2
  have hu := Uniform.split_event e.event_dense (fun z => (f (e.character z)).card ≤ d)
  simpa only [not_le] using hu.resolve_left hv

include T in
theorem common {d : ℕ} (hc : ∀ χ, E χ → (f χ).card ≤ d) (colors l M : ℕ) :
    ∃ u : ℕ, Nonempty (Series s c
      (fun χ => E χ ∧ free (f χ) u (MRChecks.Windows.upper colors l M u)) a b J (ε/2)) := by
  let F := fun w v => Uniform.Dense (ε/2) (fun z => (T.trial v).event z ∧
    free (f ((T.trial v).character z)) (cut colors l M w)
      (MRChecks.Windows.upper colors l M (cut colors l M w)))
  have he : ∃ w ∈ range (2*(d+1)), ∃ᶠ v in atTop, F w v := by
    by_contra! hn
    have hh : ∀ᶠ v in atTop, ∀ w ∈ range (2*(d+1)), ¬ F w v :=
      (eventually_all_finset _).mpr fun w hw => hn w hw
    obtain ⟨v,hv⟩ := hh.exists
    let e := T.trial v
    let _ (t : e.T) : Fintype (e.Slot t) := @Fintype.ofFinite _ (e.options t).2
    obtain ⟨w,hw,h⟩ := Uniform.window e.event_dense (fun z => f (e.character z)) d
      (fun z hz => hc _ ((e.event_character z).mp hz).2) colors l M
    exact hv w hw h
  obtain ⟨w,_,hw⟩ := he
  exact ⟨cut colors l M w,T.retain _ hw⟩

theorem alternative (colors l cap : ℕ) (he : 0 < ε) (p : ℕ) :
    T.manyLengths f ∨
    ∃ M u : ℕ, cap ≤ M ∧ 1/((p:ℝ)-1) < (ε/2/2) * ((M:ℝ)-cap) ∧
      ∃ d : ℕ, Nonempty (Series s c
        (fun χ => (E χ ∧ (f χ).card ≤ d) ∧
          free (f χ) u (MRChecks.Windows.upper colors l M u)) a b J (ε/2/2)) := by
  by_cases h : T.manyLengths f
  · exact Or.inl h
  obtain ⟨d,⟨T'⟩⟩ := T.truncate f h
  obtain ⟨M,hc,hm⟩ := MRChecks.Density.chooseScales p _ (half_pos (half_pos he)) cap
  obtain ⟨u,hu⟩ := T'.common f (d := d) (fun _ h => h.2) colors l M
  exact Or.inr ⟨M,u,hc,hm,d,hu⟩

end Series
end Sampling
end MRField
#print axioms MRField.Sampling.Series.alternative
