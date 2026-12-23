import MRField.SampleType
import MRField.Unreserved
import MRField.Axes

/-! # Every live slot has a balanced sample over an arbitrary bounded history -/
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
variable {s' : Setup h (p^(m+1))}
    (e : Experiment s' Auxiliary.byOrder E x U a b i J ε)
    {Γ D : Type} [Group Γ] [Group D] [Fintype Γ] [Fintype D]
    {π : GK (Arch.number k) →* Γ} {f : Γ →* D}
local notation "K₀" => Arch.number k

def blocked (z : e.Vector) (t : e.T) :=
  Symbols.exclude s'.S (e.places z (e.others t)) ∅

theorem slot_sample (odd : 2 < p)
    (hb : Auxiliary.Estimates s' a U x i B) (z : e.Vector) (t : e.T)
    [Fintype (e.Slot t)] (hu : ¬ frozen t.val)
    (hπ : Function.Surjective π) (he : (f.comp π).ker = GKrel K₀ L)
    (hg : Nat.card Γ ≤ B) (hl : IsLocallyConstant π) (hq : Quiet π (e.blocked z t)) :
    Nonempty (SampleLaw π f (8*width i) (fun w : e.Slot t => primeElement w.val.1)) := by
  have hne : Nonempty (e.Slot t) := (e.options t).1
  rcases t with ⟨w,hw⟩
  rcases w with w|⟨j,y⟩
  · exact (hu (by simp [frozen])).elim
  let t : e.T := ⟨Sum.inr (j,y),hw⟩
  have ho : Other s'.S (e.places z (e.others t)) U x i j :=
    prepare e.scale.lower e.ready e.degrees hw (e.others t) (e.others t).injective
      (fun u he => u.prop (Subtype.ext he)) (fun u => z ((e.others t) u))
  have hd (r : e.Slot t) : r.val.1.f = 1 := by
    apply e.degrees t r
    have h := ((Primes.Cells.options _ (zero_lt_one.trans_le e.scale.lower) i j y _).mp r.prop.1).1
    exact (Sites.lower (zero_lt_one.trans_le e.scale.lower) i j).trans_lt h
  exact sample_type (b := y) (j := j) (s₀ := s') odd hd e.scale.lower e.scale.enough
    ho (e.length (e.others t)) hb hπ he hg hl hq

end Experiment
end Sampling
end MRField

#print axioms MRField.Sampling.Experiment.slot_sample
