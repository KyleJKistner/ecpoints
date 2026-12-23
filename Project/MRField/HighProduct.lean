import MRField.PlaceChoice
import MRField.Truncated
import MRField.RankEscape

/-! # High surviving rank forces a dense product event for a fixed finite family -/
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

def signed (φ : SAV.GK k →* Indices p d) (b : Bool) : Labels k p d :=
  fun _ => if b then φ⁻¹ else φ

def excess (V : SAV.AbVar k) (hd : d < m+1) (μ : Places k q₀)
    (hn : 1 < p^(m+1)) (l r : ℕ) (z : ∀ u, pairs u) :=
  ∃ b : Bool, high V p d l r (signed (e.localModel hj hd hn z) b)
    (e.positions hj V d μ z univ)

theorem retained_agreement
    (he : values (e.tags hj z) = e.letters (e.entry hj) (e.atoms hj z)
      (e.character (e.realization hj z w))) :
    let φ := e.projected hj hd (e.realization hj z w)
    let θ := e.localModel hj hd hn z
    let s := e.positions hj V d μ z univ
    Agrees φ (signed θ false) s ∧ Agrees φ⁻¹ (signed θ true) s := by
  have agree : ∀ v ∈ e.positions hj V d μ z univ,
      ∀ g ∈ groupAt k v, e.localModel hj hd hn z g =
        e.projected hj hd (e.realization hj z w) g := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    exact e.model_at hj hd hn z u _ (e.extend_away _ _ _ u)
      (congrFun he.symm u) _ (μ.atPoint _)
  refine ⟨agree,?_⟩
  intro v hv g hg
  exact congrArg Inv.inv (agree v hv g hg)

theorem retained_rank (ho : optimal V p d l)
    (he : values (e.tags hj z) = e.letters (e.entry hj) (e.atoms hj z)
      (e.character (e.realization hj z w)))
    (hr : 2*(r + stepSize V p d * (s'.S.card+1)) <
      depthRank V p d (m+1) l (e.character (e.realization hj z w))) :
    e.excess hj V hd μ hn l r z := by
  obtain ⟨hh,hf⟩ := e.retained_agreement hj hd V μ hn z w he
  have h := retained_high _ _ _ ho _ _ _ (e.cover_sites hj hd V μ z w) hh hf
    (e.omitted_bound hj hd V z w) hr
  exact h.elim (fun h' => ⟨false,h'⟩) (fun h' => ⟨true,h'⟩)

theorem dense_product (ho : optimal V p d l) {η : ℝ} (he : 0 ≤ η)
    {P : e.Vector → Prop} (hp : Uniform.Dense η P)
    (large : ∀ x, P x → 2*(r + stepSize V p d * (s'.S.card+1)) <
      depthRank V p d (m+1) l (e.character x)) :
    Uniform.Dense (η - 8*width i) (e.excess hj V hd μ hn l r) := by
  let Q := fun (u : e.Away (e.entry hj)) (q : slots → qbar) =>
    ∀ y : GroupOf slots q₀, values y = q →
      e.excess hj V hd μ hn l r (fun v => (u v,y v))
  have cover : ∀ u b, P (e.extend (e.entry hj) u b) → Q u
      (e.letters (e.entry hj) u (e.character (e.extend (e.entry hj) u b))) :=
    fun u b h y hy => e.retained_rank hj hd V μ hn (fun v => (u v,y v)) b r ho hy (large _ h)
  let f (v : slots) : Fintype (pairs v) :=
    let _ : Fintype (e.Slot v.val) := @Fintype.ofFinite _ (e.options v.val).2
    inferInstanceAs (Fintype (e.Slot v.val × Circle q₀))
  exact (e.label_product hj hn Q he hp cover).weaken fun z hz => hz (e.tags hj z) rfl

end Experiment
end Sampling
end MRField

#print axioms MRField.Sampling.Experiment.dense_product
