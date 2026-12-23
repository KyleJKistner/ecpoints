import MRField.RetainedBudget
import MRField.ActualStrike
import MRField.SamplingCost

/-! # A positive mass subseries with two bounded residual spaces -/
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

namespace Series
variable (T : Series s' Auxiliary.byOrder (atLayer V p d (m+1)) a b J ε)

theorem retain_budget (hd : d < m+1) (hb : 0 < b) (he : 0 < ε) (odd : 2 < p)
    (ho : optimal V p d l) (clean : ∀ v ∉ s'.S, Good V p v.resPrime)
    (base : (F₀.π.comp back).ker = GKrel K₀ L)
    (all : T.everyBase)
    {c₀ : ℕ} (hc : ∀ N : Candidates V p d l, ∀ H : Block N, covered N H F₀.π odd c₀)
    {ρ : ℝ} (hr : 0 < ρ)
    (enough : ∀ δ : ℝ, 0 < δ → ∃ (ξ : ℝ) (B q : ℕ) (P : Bounds), 0 < ξ ∧
      margins F₀ a b J ρ δ ξ B c₀ q P) :
    ∃ r, Nonempty (Series s' Auxiliary.byOrder
      (fun χ => atLayer V p d (m+1) χ ∧ limited V p d (m+1) l r χ) a b J (ε/2)) := by
  obtain ⟨η,δ,hη,hδ,cost,small⟩ := control_cost V p d l hr he
  obtain ⟨ξ,B,q,P,hξ,hm⟩ := enough δ hδ
  have hn : 1 < p^(m+1) := hp.out.one_lt.trans_le
    (le_self_pow₀ hp.out.one_lt.le (Nat.succ_ne_zero m))
  have he' : 0 < ε/8 := by positivity
  obtain ⟨r,hr'⟩ := exists_nat_gt (totalCost V p d l P / (ε/8))
  have hc' := (div_lt_iff₀' he').mp hr'
  let R := r + stepSize V p d * (s'.S.card+1)
  refine ⟨R,T.retain _ ?_⟩
  have ht : Tendsto (fun q => b*(T.index q:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp T.long).const_mul_atTop hb
  intro bad
  obtain ⟨v,hv,est,hx,hi,hq,hw⟩ := (bad.and ((T.all_orders all B).and
      ((T.error.eventually (gt_mem_nhds hξ)).and ((ht.eventually (eventually_ge_atTop 4)).and
        ((T.enough hb 1).and (T.error.eventually (gt_mem_nhds he'))))))).exists
  let e := T.trial v
  let j := (e.first hq).which 0
  have hj : Sum.inr (j,none) ∈ e.T := (e.first hq).present 0
  let μ := defaultPlaces k (p^(m+1))
  let _ (t : e.T) : Fintype (e.Slot t) := @Fintype.ofFinite _ (e.options t).2
  have poor := (Uniform.split_event e.event_dense (fun z =>
    limited V p d (m+1) l R (e.character z))).resolve_left hv
  have dense := e.dense_cost hj hd V hn r ho (by positivity : 0 ≤ ε/2) poor (fun _ h => h.2)
  change 8*width (T.index v) < ε/8 at hw
  obtain ⟨t,charged⟩ := e.select_charged hj hd V μ hn P r (η := η)
    (ξ := ε/2 - 8*width (T.index v)) (by linarith) dense
    (hc'.le.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)))
  have pass := e.actual_strikes hj hd V μ hn t δ clean F₀ base odd est
    (hc t.2) (hm t.2).2.2 (le_of_lt hx)
  exact e.no_charged hj hd V μ hn t δ clean P hb hi hr hη.le hδ.le
    (small t.2) (hm t.2).1 (hm t.2).2.1 r pass charged

end Series
end Sampling
end MRField
#print axioms MRField.Sampling.Series.retain_budget
