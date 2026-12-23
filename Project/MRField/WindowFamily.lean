import MRField.WindowSeries
import MRField.Stabilized

/-!
# Selecting one precision and the number of directions

The common bound on the number of lengths is fixed before the
number of colors, the comparison loss and the endpoint score cap.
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

variable (f : Character k → Finset ℕ)

def trimmed (E : Character k → Prop) (f : Character k → Finset ℕ)
    (d colors l M u : ℕ) (χ : Character k) :=
  (E χ ∧ (f χ).card ≤ d) ∧
    MRChecks.Windows.free (f χ) u (MRChecks.Windows.upper colors l M u)

structure Window (s : Setup h n) (c : Atom (Arch.number k) n → A)
    (E : Character k → Prop) (f : Character k → Finset ℕ)
    (a b : ℝ) (J : ℕ) (ε : ℝ) (p d colors l cap : ℕ) where
  M : ℕ
  u : ℕ
  large : cap ≤ M
  strict : 1/((p:ℝ)-1) < (ε/2/2) * ((M:ℝ)-cap)
  seq : Series s c (trimmed E f d colors l M u) a b J (ε/2/2)
  family : seq.Family (MRChecks.Windows.width colors l M u)

theorem select (T : Series s c E a b J ε) (he : 0 < ε) (hb : 0 < b) (p : ℕ) :
    T.manyLengths f ∨ ∃ d : ℕ, ∀ colors l cap : ℕ,
      Nonempty (Window s c E f a b J ε p d colors l cap) := by
  by_cases h : T.manyLengths f
  · exact Or.inl h
  obtain ⟨d,⟨T'⟩⟩ := T.truncate f h
  refine Or.inr ⟨d,fun colors l cap => ?_⟩
  obtain ⟨M,hc,hm⟩ := MRChecks.Density.chooseScales p _ (half_pos (half_pos he)) cap
  obtain ⟨u,⟨T''⟩⟩ := T'.common f (d := d) (fun _ h => h.2) colors l M
  exact ⟨⟨M,u,hc,hm,T'',(T''.family hb _).some⟩⟩

namespace Window
variable {f} {colors l cap d : ℕ} (W : Window s c E f a b J ε p d colors l cap)

abbrev count := MRChecks.Windows.width colors l W.M W.u
abbrev top := MRChecks.Windows.upper colors l W.M W.u
abbrev schedule := MRChecks.Windows.schedule colors l W.M W.u

omit hp in
theorem enough (i : ℕ) :
    W.u + l + 4 ≤ W.schedule.n i := MRChecks.Windows.enough _ _ _ _ _

omit hp in
theorem holds (t : ℕ) (z : (W.family.panels t).Vertex)
    (hz : (W.family.panels t).favorable z) :
    let χ := (W.family.panels t).χ z
    E χ ∧ (f χ).card ≤ d ∧ MRChecks.Windows.free (f χ) W.u W.top := by
  have hs := ((W.family.panels t).favorable_iff z).mp hz
  exact ⟨hs.2.1.1,hs.2.1.2,hs.2.2⟩

end Window
end Series
end Sampling
end MRField
#print axioms MRField.Sampling.Series.select
#print axioms MRField.Sampling.Series.Window.holds
