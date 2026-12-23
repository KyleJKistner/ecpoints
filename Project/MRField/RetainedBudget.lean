import MRField.BudgetLattice

/-! # The finite product controls the chosen coefficient spaces before the support is trimmed -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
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

namespace Experiment
open Symbols Finset
open scoped BigOperators
open Ambient Orbit
variable {s' : Setup h (p^(m+1))} {c' : Atom (Arch.number k) (p^(m+1)) → A}
    (e : Experiment s' c' E x U a b i J ε) (hj : Sum.inr (j,none) ∈ e.T)
    {d l : ℕ} (hd : d < m+1) (V : SAV.AbVar k)
local notation "slots" => e.Retained (e.entry hj)
local notation "pairs" => e.Decorated (e.entry hj)
local notation "q₀" => p^(m+1)
variable (μ : Places k (p^(m+1))) (hn : 1 < p^(m+1)) (z : ∀ u, e.Decorated (e.entry hj) u)
    (w : e.Slot (e.entry hj)) (r : ℕ)
open Change


local notation "μ₀" => defaultPlaces k (p^(m+1))

theorem marking_standard :
    standard k (e.positions hj V d μ₀ z univ ∪ e.omitted hj V hd z w) := by
  intro v hv
  rcases mem_union.mp hv with h|h
  · obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact congrArg placeMark (site_mark _)
  rcases mem_insert.mp (mem_filter.mp h).1 with he|he
  · rw [he,site_mark]
  obtain ⟨w,_,rfl⟩ := mem_image.mp he
  rw [site_mark]

theorem retained_cost (ho : optimal V p d l)
    (he : values (e.tags hj z) = e.letters (e.entry hj) (e.atoms hj z)
      (e.character (e.realization hj z w)))
    (hr : ¬ limited V p d (m+1) l (r + stepSize V p d * (s'.S.card+1))
      (e.character (e.realization hj z w))) :
    e.excess hj V hd μ₀ hn l r z := by
  by_contra bad
  have cover := e.cover_sites hj hd V μ₀ z w
  have small := e.omitted_bound hj hd V z w
  obtain ⟨agree,rev⟩ := e.retained_agreement hj hd V μ₀ hn z w he
  have lc := e.projected_lc hj hd (e.realization hj z w)
  apply hr
  refine ⟨projected_order _ (e.exact_order _ hj) hd,_,e.marking_standard hj hd V z w,cover,?_,?_⟩
  · exact budget_of_low ho lc cover agree (fun h => bad ⟨false,h⟩) small
  exact budget_of_low ho (inv_lc lc) (reverse_cover _ cover) rev (fun h => bad ⟨true,h⟩) small

theorem dense_cost (ho : optimal V p d l) {η : ℝ} (he : 0 ≤ η)
    {P : e.Vector → Prop} (hp : Uniform.Dense η P)
    (large : ∀ x, P x → ¬ limited V p d (m+1) l (r + stepSize V p d * (s'.S.card+1)) (e.character x)) :
    Uniform.Dense (η - 8*width i) (e.excess hj V hd (defaultPlaces k q₀) hn l r) := by
  let Q := fun (u : e.Away (e.entry hj)) (q : slots → qbar) =>
    ∀ y : GroupOf slots q₀, values y = q →
      e.excess hj V hd (defaultPlaces k q₀) hn l r (fun v => (u v,y v))
  have cover : ∀ u b, P (e.extend (e.entry hj) u b) → Q u
      (e.letters (e.entry hj) u (e.character (e.extend (e.entry hj) u b))) :=
    fun u b h y hy => e.retained_cost hj hd V hn (fun v => (u v,y v)) b r ho hy (large _ h)
  let f (v : slots) : Fintype (pairs v) :=
    let _ : Fintype (e.Slot v.val) := @Fintype.ofFinite _ (e.options v.val).2
    inferInstanceAs (Fintype (e.Slot v.val × Circle q₀))
  exact (e.label_product hj hn Q he hp cover).weaken fun z hz => hz (e.tags hj z) rfl

end Experiment
end Sampling
end MRField
#print axioms MRField.Sampling.Experiment.dense_cost
