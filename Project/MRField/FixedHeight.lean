import MRField.BudgetFailure

/-! # Choose all lattice losses before enlarging the split field or reserving places -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7900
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


def fixed_budget (s : Setup h (p^(m+1))) (V : SAV.AbVar k) (d loss : ℕ) :=
  ∃ (a b : ℝ) (J : ℕ), 0 < a ∧ 0 < b ∧ 0 < J ∧ 2*a ≤ b*J ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ (r D : ℕ), ∀ colors l cap : ℕ,
      Nonempty (Series.Window s Auxiliary.byOrder (budget_event V p d (m+1) loss r)
        (Change.obstacles V p d (m+1)) a b J ε p D colors l cap)

def forced_after (L : IntermediateField ℚ ℂ) (S : Finset (FinPlace (Arch.number k)))
    (p m : ℕ) [Fact p.Prime] (height : Fin (m+1) → ℕ) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (h' : Arch.number k ≤ K)
    (y : Setup h' (p^(m+1))), L ≤ K → S ⊆ y.S →
    ¬ QuestionA V p (m+1) → ∃ i : Fin (m+1), fixed_budget y V i (height i)

theorem prepare_first (odd : 2 < p) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K₀ ≤ L)
      (s : Setup h (p^(m+1))) (height : Fin (m+1) → ℕ),
      (∀ v ∉ s.S, Good V p v.resPrime) ∧ forced_after V L s.S p m height := by
  obtain ⟨L,hL,h,s,clean,ready⟩ := layers_ready V p m
  have one (i : Fin (m+1)) := ready i i.isLt
  choose height options using one
  refine ⟨L,hL,h,s,height,clean,?_⟩
  intro K hK h' y le sub hf
  obtain ⟨d,hd,a,b,ha,hb,hT⟩ := prepared_series V y odd hf
  let i : Fin (m+1) := ⟨d,hd⟩
  let l := height i
  obtain ⟨base,ho,eq⟩ := options i
  have incl : GKrel K₀ K ≤ (base.π.comp back).ker := by
    rw [eq]
    exact (GKrel_le_iff h').mpr le
  have := y.gal
  obtain ⟨F₀,hbase⟩ := refine_base base incl
  have good : ∀ v ∉ y.S, Good V p v.resPrime :=
    fun v hv => clean v (fun hv' => hv (sub hv'))
  obtain ⟨c₀,hc⟩ := all_covered V d l F₀.π odd F₀.lc
  obtain ⟨J,ρ,hJ,long,hr,enough⟩ := allowances F₀ ha hb c₀
  obtain ⟨ε,he,T,all⟩ := hT J hJ long ℕ Auxiliary.byOrder
  obtain ⟨r,⟨T'⟩⟩ := T.retain_budget V F₀ hd hb he odd ho good hbase all hc hr enough
  refine ⟨i,a,b,J,ha,hb,hJ,long,ε/2,half_pos he,r,?_⟩
  exact budget_select V (half_pos he) hb T'


end Sampling
end MRField
#print axioms MRField.Sampling.prepare_first
