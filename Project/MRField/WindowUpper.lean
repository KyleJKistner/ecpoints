import MRField.WindowPanel
import MRField.TwistWindows
import MRField.Release.QAProbeTransfer
import MRField.Release.QAInterpActual

/-! # A sampled upper vertex supplies both gaps, with the very same endpoints -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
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


open QAProbe MRChecks.Tags QAInterp
variable {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    (r : (W.series he hn menu).Program Γ Λ)
    (palette : Γ → Fin W.count → Fin colors)
    (q : Vertex (Fin W.count)) (draw : Options ((W.series he hn menu).X a₀))

local notation "Z" => W.series he hn menu
local notation "ω" => Marked.observe W.family (half_pos (half_pos he)) hn menu r a₀ draw
local notation "S" => description (L := Λ) palette

theorem paint_at {i₀ : Γ} (code : ω ∈ (S).code i₀ q) :
    (Z).event a₀ (atPoint ((Z).X a₀) q draw) ∧ (r a₀).paint (atPoint ((Z).X a₀) q draw) = i₀ := by
  change (if (Z).event a₀ (atPoint ((Z).X a₀) q draw) then some ((r a₀).paint (atPoint ((Z).X a₀) q draw)) else none) = some i₀ at code
  by_cases h₀ : (Z).event a₀ (atPoint ((Z).X a₀) q draw)
  · rw [ite_eq_left h₀] at code
    exact ⟨h₀,Option.some.inj code⟩
  simp [h₀] at code

theorem target_at (good : ω ∈ (S).B q) : (Z).event a₀ (atPoint ((Z).X a₀) q draw) :=
  ((r a₀).target ((Z).event a₀) (atPoint ((Z).X a₀) q draw)).mp good

theorem both_at (good : ω ∈ (S).B q) :
    atLayer V p t (m+1) ((W.atPanel a₀).χ (W.forget he hn menu a₀ (atPoint ((Z).X a₀) q draw))) ∧ Ambient.limited V p t (m+1) B R ((W.atPanel a₀).χ (W.forget he hn menu a₀ (atPoint ((Z).X a₀) q draw))) ∧
    ∀ hχ : orderOf (submark p (m+1) t ((W.atPanel a₀).χ (W.forget he hn menu a₀ (atPoint ((Z).X a₀) q draw)))) = p^(t+1), ∀ b : Bool,
      MRChecks.Windows.free (Change.excluded V (signed b ((W.atPanel a₀).χ (W.forget he hn menu a₀ (atPoint ((Z).X a₀) q draw))) hχ) (signed_lc b ((W.atPanel a₀).χ (W.forget he hn menu a₀ (atPoint ((Z).X a₀) q draw))) hχ)) W.u W.top := by
  obtain ⟨_,layer,budget,gap⟩ := W.at_event he hn menu a₀ (atPoint ((Z).X a₀) q draw)
    (W.target_at he hn menu a₀ r palette q draw good)
  refine ⟨layer,budget,?_⟩
  intro hχ side
  rw [Change.obstacles,dite_eq_left hχ] at gap
  cases side
  · exact fun i hi => gap i (Finset.mem_union_left _ hi)
  exact fun i hi => gap i (Finset.mem_union_right _ hi)

theorem space_for_loss (D : Finset (Fin W.count)) (z : Fin W.count) (hz : z ∈ D)
    (size : W.u + l + 4 ≤ D.card) {loss : ℕ} (low : loss ≤ l) :
    loss + (1 + ((D.erase z).card + 1)) ≤ W.top ∧ W.u + loss + 2 ≤ (D.erase z).card := by
  have upper : W.top = W.count + l + 2 := rfl
  have bound : D.card ≤ W.count := (Finset.card_le_univ _).trans (by simp)
  rw [Finset.card_erase_of_mem hz]
  omega

end Series.Window
end Sampling
end MRField
#print axioms MRField.Sampling.Series.Window.paint_at
#print axioms MRField.Sampling.Series.Window.both_at
#print axioms MRField.Sampling.Series.Window.space_for_loss
