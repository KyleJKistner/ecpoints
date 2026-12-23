import MRField.BudgetSeries
import MRField.ReadyLayers
import MRField.PrecisionChoice

/-! # A failure of Question A forces uniform residual bounds and common lifting precision -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6800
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


open Experiment Ambient MRChecks.Quotas MRScout.Residual.Blocks
variable (V : SAV.AbVar k) {d l : ℕ} {s' : Setup h (p^(m+1))}
    (F₀ : FixedBase V p d l)
local notation "K₀" => Arch.number k
local notation "back" => MulEquiv.toMonoidHom (MulEquiv.symm (Arch.group k))

abbrev budget_event (V : SAV.AbVar k) (p d m L r : ℕ) [Fact p.Prime] (χ : Character k) :=
  atLayer V p d m χ ∧ limited V p d m L r χ

def budget_scenario (s : Setup h (p^(m+1))) (V : SAV.AbVar k) (d : ℕ) :=
  ∃ (a b : ℝ) (J : ℕ), 0 < a ∧ 0 < b ∧ 0 < J ∧ 2*a ≤ b*J ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ (L r D : ℕ), ∀ colors l cap : ℕ,
      Nonempty (Series.Window s Auxiliary.byOrder (budget_event V p d (m+1) L r)
        (Change.obstacles V p d (m+1)) a b J ε p D colors l cap)

theorem budget_select {r : ℕ} (he : 0 < ε) (hb : 0 < b)
    (T : Series s' Auxiliary.byOrder (budget_event V p d (m+1) l r) a b J ε) :
    ∃ D : ℕ, ∀ colors B cap : ℕ,
      Nonempty (Series.Window s' Auxiliary.byOrder (budget_event V p d (m+1) l r)
        (Change.obstacles V p d (m+1)) a b J ε p D colors B cap) := by
  apply (T.select (Change.obstacles V p d (m+1)) he hb p).resolve_left
  intro bad
  obtain ⟨i,hi⟩ := (bad (l+2*r)).exists
  obtain ⟨z,hz,high⟩ := hi.nonempty (half_pos he).le
  exact high.not_ge (limited_lengths (((T.trial i).event_character z).mp hz).2.2)

theorem forced_budget (s : Setup h (p^(m+1))) (odd : 2 < p)
    (clean : ∀ v ∉ s.S, Good V p v.resPrime)
    (ready : ∀ d < m+1, ∃ (l : ℕ) (b : FixedBase V p d l),
      optimal V p d l ∧ (b.π.comp back).ker = GKrel K₀ L)
    (hf : ¬ QuestionA V p (m+1)) :
    ∃ d < m+1, budget_scenario s V d := by
  obtain ⟨d,hd,a,b,ha,hb,hT⟩ := prepared_series V s odd hf
  obtain ⟨l,F₀,ho,base⟩ := ready d hd
  obtain ⟨c₀,hc⟩ := all_covered V d l F₀.π odd F₀.lc
  obtain ⟨J,ρ,hJ,long,hr,enough⟩ := allowances F₀ ha hb c₀
  obtain ⟨ε,he,T,all⟩ := hT J hJ long ℕ Auxiliary.byOrder
  obtain ⟨r,⟨T'⟩⟩ := T.retain_budget V F₀ hd hb he odd ho clean base all hc hr enough
  refine ⟨d,hd,a,b,J,ha,hb,hJ,long,ε/2,half_pos he,l,r,?_⟩
  exact budget_select V (half_pos he) hb T'

theorem necessary_budget (odd : 2 < p) (hf : ¬ QuestionA V p (m+1)) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K₀ ≤ L)
        (s : Setup h (p^(m+1))), (∀ v ∉ s.S, Good V p v.resPrime) ∧
      ∃ d < m+1, budget_scenario s V d := by
  obtain ⟨L,hL,h,s,clean,ready⟩ := layers_ready V p m
  exact ⟨L,hL,h,s,clean,forced_budget V s odd clean ready hf⟩

end Sampling
end MRField
#print axioms MRField.Sampling.necessary_budget
