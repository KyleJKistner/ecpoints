import MRField.Widen
import MRField.BudgetLattice
import MRField.SelectedObstruction

/-! # Actual marked prime sets in the selected window -/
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
  {p m t d l cap colors R : ℕ} [hp : Fact p.Prime] {s : Setup h (p^(m+1))}
  {A : Type} {c : Atom (Arch.number k) (p^(m+1)) → A}
  {H a b U ε : ℝ} {x B i j J : ℕ} {V : SAV.AbVar k}


namespace Series.Window
open Arrays
variable (W : Window s c (fun χ => atLayer V p t (m+1) χ ∧ Ambient.limited V p t (m+1) B R χ)
    (Change.obstacles V p t (m+1)) a b J ε p d colors l cap)
    (he : 0 < ε) (hn : 1 < p^(m+1))
    (menu : ℕ → Fin W.count → Menu L (p^(m+1))) (a₀ : ℕ)

abbrev atPanel :=
  (W.family.panels a₀).widen (E' := atLayer V p t (m+1)) (fun _ h => h.1.1.1)

abbrev atInput := ∀ i, (W.series he hn menu).X a₀ i

def forget (z : W.atInput he hn menu a₀) : (W.atPanel a₀).Vertex :=
  (W.family.mark (half_pos (half_pos he)) hn menu).forget a₀ z

theorem underlying (z : W.atInput he hn menu a₀) (i : Fin W.count) :
    W.forget he hn menu a₀ z i = (W.atPanel a₀).unmark hn i (menu a₀ i) (z i) := rfl

theorem at_event (z : W.atInput he hn menu a₀)
    (hz : (W.series he hn menu).event a₀ z) :
    let F := W.atPanel a₀
    let u := W.forget he hn menu a₀ z
    let χ := F.χ u
    F.favorable u ∧ atLayer V p t (m+1) χ ∧ Ambient.limited V p t (m+1) B R χ ∧
      MRChecks.Windows.free (Change.obstacles V p t (m+1) χ) W.u W.top := by
  obtain ⟨⟨hl,hr⟩,_,gap⟩ := W.holds a₀ (W.forget he hn menu a₀ z) hz
  exact ⟨(W.family.panels a₀).widen_favorable (fun _ h => h.1.1.1) _ hz,hl,hr,gap⟩

include he in
theorem reference_exists : Nonempty (W.atPanel a₀).Vertex := by
  have ht := half_pos (half_pos he)
  exact ⟨((W.family.panels a₀).vertex ht.le).choose⟩

theorem count_pos : 0 < W.count := by
  unfold count MRChecks.Windows.width
  omega

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.at_event
#print axioms MRField.Sampling.Series.Window.underlying
