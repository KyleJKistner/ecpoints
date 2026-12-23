import MRField.JointTrial

/-!
# A uniform finite-trial supply for every approximation of the old event

The ranks, group exponents, and representation bounds can depend on
the doubled grid. They are fixed before taking the size limit.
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


open Arrays Phase Experiment.Axes.Panel Finset
open MRChecks.Relabel MRChecks.Tags MeasureTheory
namespace Series.Family
variable {T : Series s c E a b J ε} {l : ℕ} (D : T.Family l)
    (he : 0 < ε) (hn : 1 < n) (menu : ℕ → Fin l → Menu L n)
    {C δ : ℝ} {d M : ℕ} {z : Fin l} {K : Finset (Fin l)}
    {q u : Vertex (Fin l)}
    {Γ Λ : Type} [Fintype Γ] [Fintype Λ]
    {A₀ F Z U₀ : Set (Records l Γ Λ)} {S V W : Finset (Tag (Fin l))} [NeZero m]
    (r : (D.rich he hn menu).Program Γ Λ)

open MRChecks.Approximation MRChecks.Predicate


def Represented (m p : ℕ) [Fact p.Prime] (C : ℝ) (q u : Vertex (Fin l)) (K : Finset (Fin l))
    (z : Fin l) (S : Finset (Tag (Fin l))) (F U₀ : Set (Records l Γ Λ)) :=
  ∀ᶠ d in atTop, let R := (r d).rules ((D.rich he hn menu).event d)
                ∃ read : Reading R p S F,
                  ∀ v, R.record v ∈ U₀ → D.JointAt he hn menu m C q u K z read v

def avoided (q u : Vertex (Fin l)) (z : Fin l) := insert (z,q z) (tags u)

theorem supply (hc : 2 ≤ C) (B₀ : Masks q K A₀) (hz : z ∈ K)
    (hF : F ∈ tests (Fin l) (Output Γ Λ) S)
    (hU : U₀ ∈ tests (Fin l) (Output Γ Λ) W)
    (skip : (z,q z) ∉ W) (diff : ∀ j, q j ≠ u j)
    (ho : Disjoint B₀.support (tags u)) (hs : Disjoint S (tags u))
    (rep : D.Represented he hn menu r m p C q u K z S F U₀)
    (disj : Disjoint V (avoided q u z))
    (hZ : Z ∈ tests (Fin l) (Output Γ Λ) V) (hd : 0 < δ) :
    ∀ᶠ d in atTop, let μ : Measure (Records l Γ Λ) := (D.rich he hn menu).law r d
                  FiniteTest p (K.erase z).card (corr μ A₀ F Z (1/(p:ℝ)))
                    (μ.real (miss (moved q u (K.erase z)) U₀ Z)) δ := by
  obtain ⟨M,G,ht⟩ := mesh_exists diff (B₀.support ∪ S ∪ V ∪ W)
  have hb : inside M B₀.support := ht.down (by intro i h; simp [h])
  have hs' : inside M S := ht.down (by intro i h; simp [h])
  have hv : inside M V := ht.down (by intro i h; simp [h])
  have hw : inside M W := ht.down subset_union_right
  have off := (disjoint_insert_right.mp disj).1
  have hh := (disjoint_insert_right.mp disj).2
  filter_upwards [D.precise m hc hd,rep] with d h₁ h₂
  obtain ⟨read,hist⟩ := h₂
  exact D.finite he hn menu G B₀ hz read hZ hF hU hb hs' hv hw ho hs hh off skip hd
    h₁.1 h₁.2.1 h₁.2.2 hist

end Series.Family
end Sampling
end MRField

#print axioms MRField.Sampling.Series.Family.supply
