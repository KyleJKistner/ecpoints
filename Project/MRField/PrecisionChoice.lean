import MRField.TwistWindows
import MRField.WindowFamily
import MRField.Abundance
import MRField.MarkedStep

/-!
# Actual matched twists on the retained grids

Given a putative failure, either the number of distinct drops escapes
every bound on positive mass, or there is a family at a common lifting
precision for every fixed choice of the scale constants.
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


open SAV
variable {t d colors l cap : ℕ} (V : AbVar k)

abbrev PreciseFamily (s : Setup h (p^(m+1))) (c : Atom (Arch.number k) (p^(m+1)) → A)
    (V : AbVar k) (t : ℕ) (a b : ℝ) (J : ℕ) (ε : ℝ) (d colors l cap : ℕ) :=
  Series.Window s c (atLayer V p t (m+1)) (Change.obstacles V p t (m+1))
    a b J ε p d colors l cap

variable {s' : Setup h (p^(m+1))} {c' : Atom (Arch.number k) (p^(m+1)) → A}

theorem matched_window (W : PreciseFamily s' c' V t a b J ε d colors l cap)
    (i : ℕ) (z : (W.family.panels i).Vertex) (hz : (W.family.panels i).favorable z) :
    let χ := (W.family.panels i).χ z
    χ ∈ marks k (p^(m+1)) (W.seq.height (W.family.stage i)) ∧
    Change.Precise V p t (m+1) W.u W.top χ := by
  have h := W.holds i z hz
  exact ⟨(((W.family.panels i).favorable_iff z).mp hz).1,Change.precise V h.1 h.2.2⟩

theorem alternatives (s : Setup h (p^(m+1))) (ho : 2 < p)
    (hf : ¬ QuestionA V p (m+1)) :
    ∃ t < m+1, ∃ (a b : ℝ) (J : ℕ), 0 < a ∧ 0 < b ∧ 0 < J ∧ 2*a ≤ b*J ∧
      ∀ (A : Type) (c : Atom (Arch.number k) (p^(m+1)) → A),
      ∃ ε : ℝ, 0 < ε ∧
        ((∃ T : Series s c (atLayer V p t (m+1)) a b J ε,
            T.manyLengths (Change.obstacles V p t (m+1))) ∨
         ∃ d : ℕ, ∀ colors l cap : ℕ, Nonempty (PreciseFamily s c V t a b J ε d colors l cap)) := by
  obtain ⟨r,hr,a,b,J,ha,hb,hj,hJ,hv⟩ := series_for V s ho hf
  refine ⟨r,hr,a,b,J,ha,hb,hj,hJ,fun A c => ?_⟩
  obtain ⟨ε,he,⟨T⟩⟩ := hv A c
  exact ⟨ε,he,(T.select (Change.obstacles V p r (m+1)) he hb p).imp_left fun h => ⟨T,h⟩⟩

end Sampling
end MRField
#print axioms MRField.Sampling.matched_window
#print axioms MRField.Sampling.alternatives
