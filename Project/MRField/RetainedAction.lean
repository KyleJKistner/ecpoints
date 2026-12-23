import MRField.Unreserved
import MRField.ProjectionData

/-! # A global representative for each decorated option vector -/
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

def atoms (z : ∀ u, pairs u) : e.Away (e.entry hj) := fun u => (z u).1
def tags (z : ∀ u, pairs u) : GroupOf slots q₀ := fun u => (z u).2

def withLabels (hn : 1 < p^(m+1)) (z : ∀ u, pairs u) : e.Vector :=
  e.extend (e.entry hj) (e.atoms hj z)
    (Classical.choose (e.every_letter hj hn (e.atoms hj z) (e.tags hj z)))

theorem with_at (hn : 1 < p^(m+1)) (z : ∀ u, pairs u) (v : slots) :
    e.withLabels hj hn z v.val = (z v).1 := e.extend_away _ _ _ _

theorem with_read (hn : 1 < p^(m+1)) (z : ∀ u, pairs u) (v : slots) :
    label (z v).1.val.1 (e.poleFor v.val (z v).1)
      (Arch.idele k (e.character (e.withLabels hj hn z))) = ((z v).2.val : qbar) :=
  congrFun (Classical.choose_spec (e.every_letter hj hn (e.atoms hj z) (e.tags hj z))) v

def localModel (hd : d < m+1)
    (hn : 1 < p^(m+1)) (z : ∀ u, pairs u) :=
  e.projected hj hd (e.withLabels hj hn z)

theorem model_at (hn : 1 < p^(m+1)) (z : ∀ u, pairs u) (v : slots) (x : e.Vector)
    (hx : x v.val = (z v).1)
    (hl : label (z v).1.val.1 (e.poleFor v.val (z v).1)
      (Arch.idele k (e.character x)) = ((z v).2.val : qbar))
    (w : Marked) (hw : Ambient.site k w = (z v).1.val.1) :
    ∀ g ∈ groupAt k w, e.localModel hj hd hn z g = e.projected hj hd x g := by
  refine e.projected_at hj hd v.val ((e.with_at hj hn z v).trans hx.symm) ?_ w ?_
  · unfold site
    rw [e.with_at hj hn z v,hx,hl,e.with_read hj hn z v]
  · unfold site
    rwa [e.with_at hj hn z v]

theorem model_same (hn : 1 < p^(m+1)) {z u : ∀ v, pairs v} (v : slots) (hv : z v = u v)
    (w : Marked) (hw : Ambient.site k w = (z v).1.val.1) :
    ∀ g ∈ groupAt k w, e.localModel hj hd hn z g = e.localModel hj hd hn u g := by
  apply e.model_at hj hd hn z v (e.withLabels hj hn u) _ _ w hw
  · rw [hv,e.with_at hj hn u v]
  · rw [hv,e.with_read hj hn u v]

end Experiment
end Sampling
end MRField

#print axioms MRField.Sampling.Experiment.with_at
#print axioms MRField.Sampling.Experiment.with_read
#print axioms MRField.Sampling.Experiment.model_same
